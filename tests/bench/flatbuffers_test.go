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
	"slices"
	"testing"

	flatbuffers "github.com/google/flatbuffers/go"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/tests/bench/internal/flatmessage"
)

func encodeFlatReading(value reading) ([]byte, error) {
	builder := flatbuffers.NewBuilder(64)
	flatmessage.ReadingStart(builder)
	flatmessage.ReadingAddId(builder, value.ID)
	flatmessage.ReadingAddTimestamp(builder, value.Timestamp)
	flatmessage.ReadingAddValue(builder, value.Value)
	flatmessage.ReadingAddSensor(builder, value.Sensor)
	flatmessage.ReadingAddActive(builder, value.Active)
	flatmessage.FinishReadingBuffer(builder, flatmessage.ReadingEnd(builder))
	return builder.FinishedBytes(), nil
}

func decodeFlatReading(frame []byte) (reading, error) {
	message := flatmessage.GetRootAsReading(frame, 0)
	return reading{
		ID: message.Id(), Timestamp: message.Timestamp(), Value: message.Value(),
		Sensor: message.Sensor(), Active: message.Active(),
	}, nil
}

func readFlatReadingID(frame []byte) (uint64, error) {
	return flatmessage.GetRootAsReading(frame, 0).Id(), nil
}

func encodeFlatBatch(value eventBatch) ([]byte, error) {
	return buildFlatBatch(value, true)
}

func encodeFlatBatchUnshared(value eventBatch) ([]byte, error) {
	return buildFlatBatch(value, false)
}

func buildFlatBatch(value eventBatch, share bool) ([]byte, error) {
	builder := flatbuffers.NewBuilder(64 + 64*len(value.Events))
	var offsets [localBatchEntries]flatbuffers.UOffsetT
	events := batchStorage(offsets[:], len(value.Events))
	for index, item := range value.Events {
		var service, operation flatbuffers.UOffsetT
		if share {
			service = builder.CreateSharedString(item.Service)
			operation = builder.CreateSharedString(item.Operation)
		} else {
			service = builder.CreateString(item.Service)
			operation = builder.CreateString(item.Operation)
		}
		flatmessage.EventStart(builder)
		flatmessage.EventAddService(builder, service)
		flatmessage.EventAddOperation(builder, operation)
		flatmessage.EventAddLatencyMicros(builder, item.LatencyMicros)
		flatmessage.EventAddStatus(builder, item.Status)
		events[index] = flatmessage.EventEnd(builder)
	}
	flatmessage.EventBatchStartEventsVector(builder, len(events))
	for _, offset := range slices.Backward(events) {
		builder.PrependUOffsetT(offset)
	}
	vector := builder.EndVector(len(events))
	flatmessage.EventBatchStart(builder)
	flatmessage.EventBatchAddId(builder, value.ID)
	flatmessage.EventBatchAddEvents(builder, vector)
	flatmessage.FinishEventBatchBuffer(builder, flatmessage.EventBatchEnd(builder))
	return builder.FinishedBytes(), nil
}

func TestFlatBuffersUnshared(t *testing.T) {
	for _, batch := range []eventBatch{sampleBatch(), sampleDistinctBatch()} {
		frame, err := encodeFlatBatchUnshared(batch)
		require.NoError(t, err)
		got, err := decodeFlatBatch(frame)
		require.NoError(t, err, "unshared batch failed to decode")
		require.Equal(t, batch, got, "unshared batch failed to round-trip")
	}
}

func BenchmarkFlatBuffersUnshared(b *testing.B) {
	b.Run("EventBatch", func(b *testing.B) {
		benchmarkEncode(b, sampleBatch(), encodeFlatBatchUnshared)
	})
	b.Run("DistinctBatch", func(b *testing.B) {
		benchmarkEncode(b, sampleDistinctBatch(), encodeFlatBatchUnshared)
	})
}

func decodeFlatBatch(frame []byte) (eventBatch, error) {
	message := flatmessage.GetRootAsEventBatch(frame, 0)
	events := make([]event, message.EventsLength())
	var item flatmessage.Event
	for index := range events {
		message.Events(&item, index)
		events[index] = event{
			Service: string(item.Service()), Operation: string(item.Operation()),
			LatencyMicros: item.LatencyMicros(), Status: item.Status(),
		}
	}
	return eventBatch{ID: message.Id(), Events: events}, nil
}

func readFlatBatchID(frame []byte) (uint64, error) {
	return flatmessage.GetRootAsEventBatch(frame, 0).Id(), nil
}

func encodeFlatAttachment(value attachment) ([]byte, error) {
	builder := flatbuffers.NewBuilder(128 + len(value.ContentType) + len(value.Data))
	return buildFlatAttachment(builder, value), nil
}

func buildFlatAttachment(builder *flatbuffers.Builder, value attachment) []byte {
	contentType := builder.CreateString(value.ContentType)
	data := builder.CreateByteVector(value.Data)
	flatmessage.AttachmentStart(builder)
	flatmessage.AttachmentAddId(builder, value.ID)
	flatmessage.AttachmentAddContentType(builder, contentType)
	flatmessage.AttachmentAddData(builder, data)
	flatmessage.FinishAttachmentBuffer(builder, flatmessage.AttachmentEnd(builder))
	return builder.FinishedBytes()
}

func decodeFlatAttachment(frame []byte) (attachment, error) {
	message := flatmessage.GetRootAsAttachment(frame, 0)
	return attachment{
		ID: message.Id(), ContentType: string(message.ContentType()),
		Data: slices.Clone(message.DataBytes()),
	}, nil
}

func readFlatAttachmentID(frame []byte) (uint64, error) {
	return flatmessage.GetRootAsAttachment(frame, 0).Id(), nil
}

func openFlatReadingID(_ testing.TB, frame []byte) func() uint64 {
	return flatmessage.GetRootAsReading(frame, 0).Id
}

func openFlatBatchID(_ testing.TB, frame []byte) func() uint64 {
	return flatmessage.GetRootAsEventBatch(frame, 0).Id
}

func openFlatAttachmentID(_ testing.TB, frame []byte) func() uint64 {
	return flatmessage.GetRootAsAttachment(frame, 0).Id
}
