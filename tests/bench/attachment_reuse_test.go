// Copyright 2026 PolitePixels Limited
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// This project stands against fascism, authoritarianism, and all forms of
// oppression. We built this to empower people, not to enable those who would
// strip others of their rights and dignity.

package bench

import (
	"bytes"
	"testing"

	"capnproto.org/go/capnp/v3"
	flatbuffers "github.com/google/flatbuffers/go"
	"github.com/stretchr/testify/require"
	"google.golang.org/protobuf/proto"

	"piko.sh/periwinkle/tests/bench/internal/capnpmessage"
	"piko.sh/periwinkle/tests/bench/internal/flatmessage"
	"piko.sh/periwinkle/tests/bench/internal/protomessage"
	"piko.sh/periwinkle/tests/bench/internal/pwkmessage"
)

func reusableAttachmentEncoder(t testing.TB, name string, capacity int) func(attachment) ([]byte, error) {
	t.Helper()
	switch name {
	case "Periwinkle":
		var encoder pwkmessage.AttachmentEncoder
		frame := make([]byte, 0, capacity)
		return func(value attachment) ([]byte, error) {
			message := pwkAttachment(value)
			var err error
			frame, err = encoder.Encode(frame[:0], &message)
			return frame, err
		}
	case "Protobuf":
		var message protomessage.Attachment
		frame := make([]byte, 0, capacity)
		return func(value attachment) ([]byte, error) {
			message.Id, message.ContentType, message.Data = value.ID, value.ContentType, value.Data
			var err error
			frame, err = proto.MarshalOptions{}.MarshalAppend(frame[:0], &message)
			return frame, err
		}
	case "FlatBuffers":
		builder := flatbuffers.NewBuilder(capacity)
		return func(value attachment) ([]byte, error) {
			builder.Reset()
			return buildFlatAttachment(builder, value), nil
		}
	case "CapnProto":
		var message capnp.Message
		t.Cleanup(message.Release)
		var output bytes.Buffer
		output.Grow(capacity)
		encoder := capnp.NewEncoder(&output)
		return func(value attachment) ([]byte, error) {
			segment, err := message.Reset(capnp.SingleSegment(nil))
			if err != nil {
				return nil, err
			}
			if err := fillCapnpAttachment(segment, value); err != nil {
				return nil, err
			}
			output.Reset()
			if err := encoder.Encode(&message); err != nil {
				return nil, err
			}
			return output.Bytes(), nil
		}
	default:
		require.FailNow(t, "unknown codec", "codec %q", name)
		return nil
	}
}

func TestAttachmentEncodeReuse(t *testing.T) {
	large := sampleAttachment()
	other := attachment{ID: large.ID + 1, ContentType: "text/plain", Data: []byte("test")}
	for _, format := range attachmentCodecs {
		t.Run(format.name, func(t *testing.T) {
			encode := reusableAttachmentEncoder(t, format.name, 0)
			for _, value := range []attachment{other, large, {}, large, other} {
				want, err := format.encode(value)
				require.NoError(t, err)
				got, err := encode(value)
				require.NoError(t, err)
				require.Equal(t, want, got, "reused encoder changed the message for ID %d", value.ID)
			}
		})
	}
}

func BenchmarkAttachmentEncodeReuse(b *testing.B) {
	value := sampleAttachment()
	for _, format := range attachmentCodecs {
		b.Run(format.name, func(b *testing.B) {
			want, err := format.encode(value)
			require.NoError(b, err)
			encode := reusableAttachmentEncoder(b, format.name, len(want))
			for range 2 {
				got, err := encode(value)
				require.NoError(b, err)
				require.Equal(b, want, got, "reused encoder changed the attachment")
			}
			benchmarkEncode(b, value, encode)
		})
	}
}

func reusableAttachmentDecoder(t testing.TB, name string) func([]byte) (attachment, error) {
	t.Helper()
	var result attachment
	switch name {
	case "Periwinkle":
		var decoder pwkmessage.AttachmentDecoder
		var message pwkmessage.Attachment
		return func(frame []byte) (attachment, error) {
			view, err := pwkmessage.OpenAttachment(frame, &verifyLimits)
			if err != nil {
				return attachment{}, err
			}
			view.DecodeInto(&message, &decoder)
			return attachment{ID: message.ID, ContentType: message.ContentType, Data: message.Data}, nil
		}
	case "Protobuf":
		var message protomessage.Attachment
		return func(frame []byte) (attachment, error) {
			if err := proto.Unmarshal(frame, &message); err != nil {
				return attachment{}, err
			}
			return attachment{ID: message.Id, ContentType: message.ContentType, Data: message.Data}, nil
		}
	case "FlatBuffers":
		return func(frame []byte) (attachment, error) {
			root := flatmessage.GetRootAsAttachment(frame, 0)
			result.copyFields(root.Id(), root.ContentType(), root.DataBytes())
			return result, nil
		}
	case "CapnProto":
		return func(frame []byte) (attachment, error) {
			message, err := capnp.Unmarshal(frame)
			if err != nil {
				return attachment{}, err
			}
			defer message.Release()
			root, err := capnpmessage.ReadRootAttachment(message)
			if err != nil {
				return attachment{}, err
			}
			contentType, err := root.ContentTypeBytes()
			if err != nil {
				return attachment{}, err
			}
			data, err := root.Data()
			if err != nil {
				return attachment{}, err
			}
			result.copyFields(root.Id(), contentType, data)
			return result, nil
		}
	default:
		require.FailNow(t, "unknown codec", "codec %q", name)
		return nil
	}
}

func (a *attachment) copyFields(id uint64, contentType, data []byte) {
	a.ID = id
	if a.ContentType != string(contentType) {
		a.ContentType = string(contentType)
	}
	a.Data = append(a.Data[:0], data...)
}

func attachmentPair(changeType bool) [2]attachment {
	first := sampleAttachment()
	second := first
	second.ID++
	second.Data = bytes.Clone(first.Data)
	for i := range second.Data {
		second.Data[i] = ^second.Data[i]
	}
	if changeType {
		second.ContentType = "application/x-record-set"
	}
	return [2]attachment{first, second}
}

func checkAttachment(t testing.TB, got, want attachment) {
	t.Helper()
	require.Equal(t, want.ID, got.ID, "decoded attachment ID")
	require.Equal(t, want.ContentType, got.ContentType, "decoded content type for ID %d", want.ID)
	if len(want.Data) == 0 {
		require.Empty(t, got.Data, "decoded data for ID %d", want.ID)
		return
	}
	require.Equal(t, want.Data, got.Data, "decoded data for ID %d", want.ID)
}

func TestAttachmentDecodeReuse(t *testing.T) {
	same, changed := attachmentPair(false), attachmentPair(true)
	small := attachment{ID: 1, ContentType: "text/plain", Data: []byte("test")}
	for _, format := range attachmentCodecs {
		t.Run(format.name, func(t *testing.T) {
			decode := reusableAttachmentDecoder(t, format.name)
			for _, value := range []attachment{small, same[0], same[1], changed[0], changed[1], {}, small} {
				frame, err := format.encode(value)
				require.NoError(t, err)
				got, err := decode(frame)
				require.NoError(t, err)
				clear(frame)
				checkAttachment(t, got, value)
			}
		})
	}
}

func TestAttachmentRoundTripAllocations(t *testing.T) {
	for _, tc := range []struct {
		name       string
		changeType bool
		limit      float64
	}{
		{"SameContentType", false, 0},
		{"ChangedContentType", true, 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			values := attachmentPair(tc.changeType)
			decode := reusableAttachmentDecoder(t, "Periwinkle")
			var frame []byte
			i := 0
			checkAllocs(t, tc.name, tc.limit, func() {
				input := pwkAttachment(values[i])
				var err error
				frame, err = pwkmessage.EncodeAttachment(frame[:0], &input)
				require.NoError(t, err)
				got, err := decode(frame)
				require.NoError(t, err)
				clear(frame)
				want := values[i]
				require.True(t, got.ID == want.ID && got.ContentType == want.ContentType && bytes.Equal(got.Data, want.Data),
					"decoded attachment differs from input")
				require.True(t, len(got.Data) == cap(got.Data), "decoded payload exposes spare capacity")
				i = 1 - i
			})
		})
	}
}

func TestAttachmentViewAllocations(t *testing.T) {
	values := attachmentPair(true)
	var frame []byte
	i := 0
	checkAllocs(t, "EncodeAndReadView", 0, func() {
		input := pwkAttachment(values[i])
		var err error
		frame, err = pwkmessage.EncodeAttachment(frame[:0], &input)
		require.NoError(t, err)
		view, err := pwkmessage.OpenAttachment(frame, &verifyLimits)
		require.NoError(t, err)
		require.True(t, view.ID() == input.ID && string(view.ContentTypeBytes()) == input.ContentType &&
			bytes.Equal(view.Data(), input.Data), "attachment view differs from input")
		i = 1 - i
	})
}

func BenchmarkAttachmentDecodeReuse(b *testing.B) {
	for _, format := range attachmentCodecs {
		b.Run(format.name, func(b *testing.B) {
			for _, changeType := range []bool{false, true} {
				name := "SameContentType"
				if changeType {
					name = "ChangedContentType"
				}
				b.Run(name, func(b *testing.B) {
					values := attachmentPair(changeType)
					decode := reusableAttachmentDecoder(b, format.name)
					var frames [2][]byte
					var got attachment
					var err error
					for i, value := range values {
						frames[i], err = format.encode(value)
						require.NoError(b, err)
						got, err = decode(frames[i])
						require.NoError(b, err)
						checkAttachment(b, got, value)
					}
					b.ReportAllocs()
					i := 0
					for b.Loop() {
						got, err = decode(frames[i])
						if err != nil {
							b.Fatal(err)
						}
						i = 1 - i
					}
					checkAttachment(b, got, values[1-i])
				})
			}
		})
	}
}

func growingAttachments() []pwkmessage.Attachment {
	const count = 64
	inputs := make([]pwkmessage.Attachment, count)
	value := pwkAttachment(sampleAttachment())
	for i := range inputs {
		inputs[i] = value
		value.ID++
		value.Data = append(value.Data, byte(i))
	}
	return inputs
}

func BenchmarkAttachmentGrowth(b *testing.B) {
	inputs := growingAttachments()
	frames := make([][]byte, len(inputs))
	for i := range inputs {
		frame, err := pwkmessage.EncodeAttachment(nil, &inputs[i])
		require.NoError(b, err)
		frames[i] = frame
	}
	for _, mode := range []string{"Fresh", "Reuse"} {
		reuse := mode == "Reuse"
		b.Run("Encode/"+mode, func(b *testing.B) {
			b.ReportAllocs()
			var frame []byte
			for b.Loop() {
				frame = nil
				for i := range inputs {
					if !reuse {
						frame = nil
					}
					var err error
					frame, err = pwkmessage.EncodeAttachment(frame[:0], &inputs[i])
					if err != nil {
						b.Fatal(err)
					}
				}
			}
			require.Equal(b, frames[len(frames)-1], frame, "encoding the last attachment changed its bytes")
		})
		b.Run("Decode/"+mode, func(b *testing.B) {
			b.ReportAllocs()
			var got pwkmessage.Attachment
			for b.Loop() {
				var decoder pwkmessage.AttachmentDecoder
				for _, frame := range frames {
					view, err := pwkmessage.OpenAttachment(frame, &verifyLimits)
					if err != nil {
						b.Fatal(err)
					}
					if reuse {
						view.DecodeInto(&got, &decoder)
					} else {
						got = view.Decode()
					}
				}
			}
			want := inputs[len(inputs)-1]
			require.Equal(b, want, got, "decoding the last attachment changed its fields")
		})
	}
}
