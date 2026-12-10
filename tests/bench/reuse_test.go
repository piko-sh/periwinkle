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
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/tests/bench/internal/pwkmessage"
	"piko.sh/periwinkle/wire"
)

type periwinkleReuseCase struct {
	name             string
	check            func(*testing.T)
	allocations      func(*testing.T)
	freshAllocations func(*testing.T)
	verify           func(*testing.B)
	benchmark        func(*testing.B)
}

func periwinkleReuseCases() []periwinkleReuseCase {
	repeated, distinct := sampleBatch(), sampleDistinctBatch()
	attachment := pwkAttachment(sampleAttachment())
	alternate := attachment
	alternate.ContentType = strings.ToUpper(attachment.ContentType)
	return []periwinkleReuseCase{
		makePeriwinkleReuseCase("Reading", 1, 0, pwkmessage.Reading(sampleReading()), nil,
			pwkmessage.EncodeReading, new(pwkmessage.ReadingEncoder).Encode,
			pwkmessage.OpenReading, pwkmessage.VerifyReading, new(pwkmessage.ReadingDecoder)),
		makePeriwinkleReuseCase("EventBatch", 1, 2, pwkBatch(repeated, nil), alternateBatch(repeated),
			pwkmessage.EncodeEventBatch, new(pwkmessage.EventBatchEncoder).Encode,
			pwkmessage.OpenEventBatch, pwkmessage.VerifyEventBatch, new(pwkmessage.EventBatchDecoder)),
		makePeriwinkleReuseCase("DistinctBatch", 2, 2, pwkBatch(distinct, nil), alternateBatch(distinct),
			pwkmessage.EncodeEventBatch, new(pwkmessage.EventBatchEncoder).Encode,
			pwkmessage.OpenEventBatch, pwkmessage.VerifyEventBatch, new(pwkmessage.EventBatchDecoder)),
		makePeriwinkleReuseCase("Attachment", 1, 2, attachment, &alternate,
			pwkmessage.EncodeAttachment, new(pwkmessage.AttachmentEncoder).Encode,
			pwkmessage.OpenAttachment, pwkmessage.VerifyAttachment, new(pwkmessage.AttachmentDecoder)),
	}
}

func alternateBatch(batch eventBatch) *pwkmessage.EventBatch {
	result := pwkBatch(batch, nil)
	first := result.Events[0].Service
	for i := range result.Events {
		if result.Events[i].Service == first {
			result.Events[i].Service = strings.ToUpper(first)
		}
	}
	return &result
}

type periwinkleRootView[View, Message, Decoder any] interface {
	*View
	Decode() Message
	DecodeInto(*Message, *Decoder)
}

type periwinkleDecoder[Decoder any] interface {
	*Decoder
	Reset()
}

type stringModeSetter interface {
	SetStrings(wire.StringMode)
}

func setDecoderStrings(decoder any, mode wire.StringMode) {
	if setter, ok := decoder.(stringModeSetter); ok {
		setter.SetStrings(mode)
	}
}

func makePeriwinkleReuseCase[Message, View, Decoder any, Root periwinkleRootView[View, Message, Decoder], Storage periwinkleDecoder[Decoder]](
	name string, maxEncode, maxDecode float64,
	value Message, alternate *Message,
	encode, reuse func([]byte, *Message, ...wire.EncodeOption) ([]byte, error),
	open func([]byte, *wire.VerifyLimits) (View, error),
	verify func([]byte, *wire.VerifyLimits) error,
	decoder Storage,
) periwinkleReuseCase {
	encodeFrame := func(t testing.TB, encode func([]byte, *Message, ...wire.EncodeOption) ([]byte, error)) []byte {
		t.Helper()
		frame, err := encode(nil, &value)
		require.NoError(t, err)
		return frame
	}
	alternateFrame := func(t testing.TB) []byte {
		t.Helper()
		frame, err := encode(nil, alternate)
		require.NoError(t, err)
		return frame
	}
	openFrame := func(t testing.TB, frame []byte) Root {
		t.Helper()
		view, err := open(frame, &verifyLimits)
		require.NoError(t, err)
		return Root(&view)
	}
	decodeInto := func(view Root, destination *Message) {
		view.DecodeInto(destination, decoder)
	}
	checkMessage := func(t testing.TB, decoded Message) {
		t.Helper()
		require.Equal(t, value, decoded, "decoded value differs from the input")
	}

	return periwinkleReuseCase{
		name: name,
		check: func(t *testing.T) {
			frame := encodeFrame(t, encode)
			if alternate != nil {
				other := alternateFrame(t)
				require.NotEqual(t, frame, other, "expected two different frames")
				require.Len(t, other, len(frame), "expected two frames of the same length")
				setDecoderStrings(decoder, wire.CopyStrings)
				var decoded Message
				decodeInto(openFrame(t, frame), &decoded)
				decodeInto(openFrame(t, other), &decoded)
				clear(other)
				require.Equal(t, *alternate, decoded, "changed string data was lost")
			}
			destination := encodeFrame(t, reuse)
			reused, err := reuse(destination[:0], &value)
			require.NoError(t, err)
			require.Equal(t, frame, reused, "reused encoder wrote different frame bytes")
			require.Same(t, &destination[0], &reused[0], "reused encoder replaced a destination with sufficient capacity")

			view := openFrame(t, frame)
			fresh := view.Decode()
			var pinned, copied Message
			setDecoderStrings(decoder, wire.PinStrings)
			decodeInto(view, &pinned)
			checkMessage(t, pinned)
			setDecoderStrings(decoder, wire.CopyStrings)
			decodeInto(view, &copied)
			clear(frame)
			checkMessage(t, fresh)
			checkMessage(t, copied)
		},
		freshAllocations: func(t *testing.T) {
			checkAllocs(t, "EncodeFresh", maxEncode, func() {
				_, err := encode(nil, &value)
				require.NoError(t, err)
			})
			frame := encodeFrame(t, encode)
			destination := make([]byte, 0, len(frame))
			checkAllocs(t, "EncodeIntoBuffer", maxEncode-1, func() {
				_, err := encode(destination, &value)
				require.NoError(t, err)
			})
			checkAllocs(t, "EncodeReuseEncoder", 1, func() {
				_, err := reuse(nil, &value)
				require.NoError(t, err)
			})
			view := openFrame(t, frame)
			var decoded Message
			checkAllocs(t, "DecodeFresh", maxDecode, func() {
				decoded = view.Decode()
			})
			checkMessage(t, decoded)
		},
		allocations: func(t *testing.T) {
			frame := encodeFrame(t, encode)
			destination := encodeFrame(t, reuse)
			view := openFrame(t, frame)
			checkAllocs(t, "EncodeReuse", 0, func() {
				_, err := reuse(destination[:0], &value)
				require.NoError(t, err)
			})
			checkAllocs(t, "Open", 0, func() {
				_, err := open(frame, &verifyLimits)
				require.NoError(t, err)
			})
			for _, mode := range verificationModes {
				limits := mode.limits
				encoded, err := encode(nil, &value, wire.WithChecksum(limits.RequireChecksum))
				require.NoError(t, err)
				checkAllocs(t, mode.name, 0, func() {
					require.NoError(t, verify(encoded, &limits))
				})
			}
			var decoded Message
			for _, mode := range decoderModes {
				setDecoderStrings(decoder, mode.policy)
				checkAllocs(t, mode.name, 0, func() {
					decodeInto(view, &decoded)
				})
				checkMessage(t, decoded)
			}
			if alternate != nil {
				current, other := view, openFrame(t, alternateFrame(t))
				setDecoderStrings(decoder, wire.CopyStrings)
				checkAllocs(t, "DecodeIntoChangedStrings", 1, func() {
					decodeInto(current, &decoded)
					current, other = other, current
				})
			}
		},
		verify: func(b *testing.B) {
			benchmarkVerify(b, value, encode, verify)
		},
		benchmark: func(b *testing.B) {
			frame := encodeFrame(b, encode)
			view := openFrame(b, frame)
			runEncode := func(name string, write func([]byte, *Message, ...wire.EncodeOption) ([]byte, error), reuseBuffer bool) {
				b.Run(name, func(b *testing.B) {
					destination := encodeFrame(b, write)
					var buffer []byte
					if reuseBuffer {
						buffer = destination[:0]
					}
					b.ReportAllocs()
					var err error
					for b.Loop() {
						destination, err = write(buffer, &value)
						if err != nil {
							b.Fatal(err)
						}
					}
					require.Equal(b, frame, destination, "encoder wrote different frame bytes")
				})
			}
			runEncode("EncodeFresh", encode, false)
			runEncode("EncodeIntoBuffer", encode, true)
			runEncode("EncodeReuseEncoder", reuse, false)
			runEncode("EncodeReuse", reuse, true)
			b.Run("DecodeFresh", func(b *testing.B) {
				b.ReportAllocs()
				var destination Message
				for b.Loop() {
					destination = view.Decode()
				}
				checkMessage(b, destination)
			})
			for _, mode := range decoderModes {
				b.Run(mode.name, func(b *testing.B) {
					var destination Message
					setDecoderStrings(decoder, mode.policy)
					decodeInto(view, &destination)
					b.ReportAllocs()
					for b.Loop() {
						decodeInto(view, &destination)
					}
					checkMessage(b, destination)
				})
			}
			if alternate != nil {
				b.Run("DecodeIntoChangedStrings", func(b *testing.B) {
					current, other := view, openFrame(b, alternateFrame(b))
					var destination Message
					setDecoderStrings(decoder, wire.CopyStrings)
					decodeInto(other, &destination)
					b.ReportAllocs()
					for b.Loop() {
						decodeInto(current, &destination)
						current, other = other, current
					}
					if other == view {
						checkMessage(b, destination)
					} else {
						require.Equal(b, *alternate, destination, "changed string data was lost")
					}
				})
			}
		},
	}
}

var (
	decoderModes = []struct {
		name   string
		policy wire.StringMode
	}{
		{"DecodeIntoCopyStrings", wire.CopyStrings},
		{"DecodeIntoPinStrings", wire.PinStrings},
	}
)

func checkAllocs(t *testing.T, name string, limit float64, run func()) {
	t.Helper()
	allocations := testing.AllocsPerRun(20, run)
	assert.LessOrEqual(t, allocations, limit, "%s allocated %g times per call, want at most %g", name, allocations, limit)
}

func TestPeriwinkleAllocations(t *testing.T) {
	for _, workload := range periwinkleReuseCases() {
		t.Run(workload.name, workload.allocations)
	}
}

func TestPeriwinkleReuse(t *testing.T) {
	for _, workload := range periwinkleReuseCases() {
		t.Run(workload.name, workload.check)
	}
}

func BenchmarkPeriwinkleReuse(b *testing.B) {
	for _, workload := range periwinkleReuseCases() {
		b.Run(workload.name, workload.benchmark)
	}
}
