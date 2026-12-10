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

	"capnproto.org/go/capnp/v3"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/tests/bench/internal/capnpmessage"
)

func encodeCapnpReading(value reading) ([]byte, error) {
	message, segment := capnp.NewSingleSegmentMessage(nil)
	defer message.Release()
	root, err := capnpmessage.NewRootReading(segment)
	if err != nil {
		return nil, err
	}
	root.SetId(value.ID)
	root.SetTimestamp(value.Timestamp)
	root.SetValue(value.Value)
	root.SetSensor(value.Sensor)
	root.SetActive(value.Active)
	return message.Marshal()
}

func decodeCapnpReading(frame []byte) (reading, error) {
	message, err := capnp.Unmarshal(frame)
	if err != nil {
		return reading{}, err
	}
	defer message.Release()
	root, err := capnpmessage.ReadRootReading(message)
	if err != nil {
		return reading{}, err
	}
	return reading{
		ID: root.Id(), Timestamp: root.Timestamp(), Value: root.Value(),
		Sensor: root.Sensor(), Active: root.Active(),
	}, nil
}

func readCapnpReadingID(frame []byte) (uint64, error) {
	message, err := capnp.Unmarshal(frame)
	if err != nil {
		return 0, err
	}
	defer message.Release()
	root, err := capnpmessage.ReadRootReading(message)
	return root.Id(), err
}

func encodeCapnpBatch(value eventBatch) ([]byte, error) {
	message, segment := capnp.NewSingleSegmentMessage(nil)
	defer message.Release()
	root, err := capnpmessage.NewRootEventBatch(segment)
	if err != nil {
		return nil, err
	}
	root.SetId(value.ID)
	events, err := root.NewEvents(int32(len(value.Events)))
	if err != nil {
		return nil, err
	}
	for index, item := range value.Events {
		entry := events.At(index)
		if err := entry.SetService(item.Service); err != nil {
			return nil, err
		}
		if err := entry.SetOperation(item.Operation); err != nil {
			return nil, err
		}
		entry.SetLatencyMicros(item.LatencyMicros)
		entry.SetStatus(item.Status)
	}
	return message.Marshal()
}

func decodeCapnpBatch(frame []byte) (eventBatch, error) {
	message, err := capnp.Unmarshal(frame)
	if err != nil {
		return eventBatch{}, err
	}
	defer message.Release()
	root, err := capnpmessage.ReadRootEventBatch(message)
	if err != nil {
		return eventBatch{}, err
	}
	list, err := root.Events()
	if err != nil {
		return eventBatch{}, err
	}
	events := make([]event, list.Len())
	for index := range events {
		item := list.At(index)
		service, err := item.Service()
		if err != nil {
			return eventBatch{}, err
		}
		operation, err := item.Operation()
		if err != nil {
			return eventBatch{}, err
		}
		events[index] = event{
			Service: service, Operation: operation,
			LatencyMicros: item.LatencyMicros(), Status: item.Status(),
		}
	}
	return eventBatch{ID: root.Id(), Events: events}, nil
}

func readCapnpBatchID(frame []byte) (uint64, error) {
	message, err := capnp.Unmarshal(frame)
	if err != nil {
		return 0, err
	}
	defer message.Release()
	root, err := capnpmessage.ReadRootEventBatch(message)
	return root.Id(), err
}

func encodeCapnpAttachment(value attachment) ([]byte, error) {
	message, segment := capnp.NewSingleSegmentMessage(nil)
	defer message.Release()
	if err := fillCapnpAttachment(segment, value); err != nil {
		return nil, err
	}
	return message.Marshal()
}

func fillCapnpAttachment(segment *capnp.Segment, value attachment) error {
	root, err := capnpmessage.NewRootAttachment(segment)
	if err != nil {
		return err
	}
	root.SetId(value.ID)
	if err := root.SetContentType(value.ContentType); err != nil {
		return err
	}
	return root.SetData(value.Data)
}

func decodeCapnpAttachment(frame []byte) (attachment, error) {
	message, err := capnp.Unmarshal(frame)
	if err != nil {
		return attachment{}, err
	}
	defer message.Release()
	root, err := capnpmessage.ReadRootAttachment(message)
	if err != nil {
		return attachment{}, err
	}
	contentType, err := root.ContentType()
	if err != nil {
		return attachment{}, err
	}
	data, err := root.Data()
	if err != nil {
		return attachment{}, err
	}
	return attachment{ID: root.Id(), ContentType: contentType, Data: slices.Clone(data)}, nil
}

func readCapnpAttachmentID(frame []byte) (uint64, error) {
	message, err := capnp.Unmarshal(frame)
	if err != nil {
		return 0, err
	}
	defer message.Release()
	root, err := capnpmessage.ReadRootAttachment(message)
	return root.Id(), err
}

func openCapnpMessage(t testing.TB, frame []byte) *capnp.Message {
	t.Helper()
	message, err := capnp.Unmarshal(frame)
	require.NoError(t, err)
	t.Cleanup(message.Release)
	return message
}

func openCapnpReadingID(t testing.TB, frame []byte) func() uint64 {
	t.Helper()
	root, err := capnpmessage.ReadRootReading(openCapnpMessage(t, frame))
	require.NoError(t, err)
	return root.Id
}

func openCapnpBatchID(t testing.TB, frame []byte) func() uint64 {
	t.Helper()
	root, err := capnpmessage.ReadRootEventBatch(openCapnpMessage(t, frame))
	require.NoError(t, err)
	return root.Id
}

func openCapnpAttachmentID(t testing.TB, frame []byte) func() uint64 {
	t.Helper()
	root, err := capnpmessage.ReadRootAttachment(openCapnpMessage(t, frame))
	require.NoError(t, err)
	return root.Id
}
