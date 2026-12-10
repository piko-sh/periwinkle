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
	"errors"
	"testing"

	"github.com/stretchr/testify/require"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"

	"piko.sh/periwinkle/tests/bench/internal/protomessage"
)

func encodeProtoReading(value reading) ([]byte, error) {
	return proto.Marshal(&protomessage.Reading{
		Id: value.ID, Timestamp: value.Timestamp, Value: value.Value,
		Sensor: value.Sensor, Active: value.Active,
	})
}

func decodeProtoReading(frame []byte) (reading, error) {
	var message protomessage.Reading
	if err := proto.Unmarshal(frame, &message); err != nil {
		return reading{}, err
	}
	return reading{
		ID: message.Id, Timestamp: message.Timestamp, Value: message.Value,
		Sensor: message.Sensor, Active: message.Active,
	}, nil
}

func readProtoReadingID(frame []byte) (uint64, error) {
	var message protomessage.Reading
	err := proto.Unmarshal(frame, &message)
	return message.Id, err
}

func encodeProtoBatch(value eventBatch) ([]byte, error) {
	messages := make([]protomessage.Event, len(value.Events))
	events := make([]*protomessage.Event, len(value.Events))
	for index, item := range value.Events {
		messages[index] = protomessage.Event{
			Service: item.Service, Operation: item.Operation,
			LatencyMicros: item.LatencyMicros, Status: item.Status,
		}
		events[index] = &messages[index]
	}
	return proto.Marshal(&protomessage.EventBatch{Id: value.ID, Events: events})
}

func decodeProtoBatch(frame []byte) (eventBatch, error) {
	var message protomessage.EventBatch
	if err := proto.Unmarshal(frame, &message); err != nil {
		return eventBatch{}, err
	}
	events := make([]event, len(message.Events))
	for index, item := range message.Events {
		events[index] = event{
			Service: item.Service, Operation: item.Operation,
			LatencyMicros: item.LatencyMicros, Status: item.Status,
		}
	}
	return eventBatch{ID: message.Id, Events: events}, nil
}

func readProtoBatchID(frame []byte) (uint64, error) {
	var message protomessage.EventBatch
	err := proto.Unmarshal(frame, &message)
	return message.Id, err
}

func encodeProtoAttachment(value attachment) ([]byte, error) {
	return proto.Marshal(&protomessage.Attachment{
		Id: value.ID, ContentType: value.ContentType, Data: value.Data,
	})
}

func decodeProtoAttachment(frame []byte) (attachment, error) {
	var message protomessage.Attachment
	if err := proto.Unmarshal(frame, &message); err != nil {
		return attachment{}, err
	}
	return attachment{ID: message.Id, ContentType: message.ContentType, Data: message.Data}, nil
}

func readProtoAttachmentID(frame []byte) (uint64, error) {
	var message protomessage.Attachment
	err := proto.Unmarshal(frame, &message)
	return message.Id, err
}

func openProtoReadingID(t testing.TB, frame []byte) func() uint64 {
	t.Helper()
	var message protomessage.Reading
	require.NoError(t, proto.Unmarshal(frame, &message))
	return message.GetId
}

func openProtoBatchID(t testing.TB, frame []byte) func() uint64 {
	t.Helper()
	var message protomessage.EventBatch
	require.NoError(t, proto.Unmarshal(frame, &message))
	return message.GetId
}

func openProtoAttachmentID(t testing.TB, frame []byte) func() uint64 {
	t.Helper()
	var message protomessage.Attachment
	require.NoError(t, proto.Unmarshal(frame, &message))
	return message.GetId
}

func projectProtoID(frame []byte) (uint64, error) {
	var id uint64
	for len(frame) > 0 {
		number, kind, n := protowire.ConsumeTag(frame)
		if n < 0 {
			return 0, protowire.ParseError(n)
		}
		if !number.IsValid() {
			return 0, errors.New("invalid top-level Protobuf field number")
		}
		frame = frame[n:]
		if number == 1 && kind == protowire.VarintType {
			id, n = protowire.ConsumeVarint(frame)
		} else {
			n = protowire.ConsumeFieldValue(number, kind, frame)
		}
		if n < 0 {
			return 0, protowire.ParseError(n)
		}
		frame = frame[n:]
	}
	return id, nil
}

func TestProjectProtoID(t *testing.T) {
	first := protowire.AppendVarint(protowire.AppendTag(nil, 1, protowire.VarintType), 42)
	nested := protowire.AppendBytes(protowire.AppendTag(nil, 2, protowire.BytesType), first)
	repeated := protowire.AppendVarint(protowire.AppendTag(append(first, nested...), 1, protowire.VarintType), 77)
	invalid := protowire.AppendVarint(protowire.AppendTag(nil, protowire.MaxValidNumber+1, protowire.VarintType), 42)
	for _, frame := range [][]byte{nil, first, nested, repeated, invalid, nested[:len(nested)-1], repeated[:len(repeated)-1]} {
		want, parseErr := readProtoBatchID(frame)
		got, err := projectProtoID(frame)
		if parseErr != nil {
			require.Error(t, err, "frame %x projected %d, parsing failed with %v", frame, got, parseErr)
			continue
		}
		require.NoError(t, err, "frame %x parsed as %d", frame, want)
		require.Equal(t, want, got, "frame %x projected ID", frame)
	}
}
