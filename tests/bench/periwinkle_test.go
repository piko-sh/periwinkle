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
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle"
	"piko.sh/periwinkle/tests/bench/internal/pwkmessage"
	"piko.sh/periwinkle/wire"
)

var (
	verifyLimits = wire.DefaultVerifyLimits()
)

func TestPeriwinkleBindings(t *testing.T) {
	source, err := os.ReadFile("schema/messages.pwk")
	require.NoError(t, err)
	definition, err := periwinkle.ParseNamed("messages.pwk", source)
	require.NoError(t, err)
	files, err := periwinkle.Generate(definition)
	require.NoError(t, err)
	for _, file := range files {
		path := filepath.Join("internal", "pwkmessage", file.Name)
		stored, err := os.ReadFile(path)
		require.NoError(t, err)
		assert.Equal(t, string(stored), string(file.Content), "%s is stale. Run go generate in tests/bench.", path)
	}
}

func encodePWKReading(value reading) ([]byte, error) {
	message := pwkmessage.Reading(value)
	return pwkmessage.EncodeReading(nil, &message)
}

func decodePWKReading(frame []byte) (reading, error) {
	view, err := pwkmessage.OpenReading(frame, &verifyLimits)
	if err != nil {
		return reading{}, err
	}
	return reading(view.Decode()), nil
}

func readPWKReadingID(frame []byte) (uint64, error) {
	view, err := pwkmessage.OpenReading(frame, &verifyLimits)
	if err != nil {
		return 0, err
	}
	return view.ID(), nil
}

func readTrustedPWKReadingID(frame []byte) (uint64, error) {
	view, err := pwkmessage.OpenReadingTrusted(frame)
	if err != nil {
		return 0, err
	}
	return view.ID(), nil
}

func pwkBatch(value eventBatch, local []pwkmessage.Event) pwkmessage.EventBatch {
	events := batchStorage(local, len(value.Events))
	for index, item := range value.Events {
		events[index] = pwkmessage.Event(item)
	}
	return pwkmessage.EventBatch{ID: value.ID, Events: events}
}

func encodePWKBatch(value eventBatch) ([]byte, error) {
	var local [localBatchEntries]pwkmessage.Event
	message := pwkBatch(value, local[:])
	return pwkmessage.EncodeEventBatch(nil, &message)
}

func decodePWKBatch(frame []byte) (eventBatch, error) {
	view, err := pwkmessage.OpenEventBatch(frame, &verifyLimits)
	if err != nil {
		return eventBatch{}, err
	}
	events := make([]event, view.EventsLen())
	if wire.SafeBuild {
		message := view.Decode()
		for index, item := range message.Events {
			events[index] = event(item)
		}
	} else {
		names := view.CloneStringSlab()
		for index := range events {
			item := view.EventsAt(index)
			events[index] = event{
				Service:       names.Pinned(item.ServiceReference()),
				Operation:     names.Pinned(item.OperationReference()),
				LatencyMicros: item.LatencyMicros(),
				Status:        item.Status(),
			}
		}
	}
	return eventBatch{ID: view.ID(), Events: events}, nil
}

func readPWKBatchID(frame []byte) (uint64, error) {
	view, err := pwkmessage.OpenEventBatch(frame, &verifyLimits)
	if err != nil {
		return 0, err
	}
	return view.ID(), nil
}

func readTrustedPWKBatchID(frame []byte) (uint64, error) {
	view, err := pwkmessage.OpenEventBatchTrusted(frame)
	if err != nil {
		return 0, err
	}
	return view.ID(), nil
}

func pwkAttachment(value attachment) pwkmessage.Attachment {
	return pwkmessage.Attachment{ID: value.ID, ContentType: value.ContentType, Data: value.Data}
}

func encodePWKAttachment(value attachment) ([]byte, error) {
	message := pwkAttachment(value)
	return pwkmessage.EncodeAttachment(nil, &message)
}

func decodePWKAttachment(frame []byte) (attachment, error) {
	view, err := pwkmessage.OpenAttachment(frame, &verifyLimits)
	if err != nil {
		return attachment{}, err
	}
	message := view.Decode()
	return attachment{ID: message.ID, ContentType: message.ContentType, Data: message.Data}, nil
}

func readPWKAttachmentID(frame []byte) (uint64, error) {
	view, err := pwkmessage.OpenAttachment(frame, &verifyLimits)
	if err != nil {
		return 0, err
	}
	return view.ID(), nil
}

func readTrustedPWKAttachmentID(frame []byte) (uint64, error) {
	view, err := pwkmessage.OpenAttachmentTrusted(frame)
	if err != nil {
		return 0, err
	}
	return view.ID(), nil
}

func openPWKReadingID(t testing.TB, frame []byte) func() uint64 {
	t.Helper()
	root, err := pwkmessage.OpenReading(frame, &verifyLimits)
	require.NoError(t, err)
	return root.ID
}

func openPWKBatchID(t testing.TB, frame []byte) func() uint64 {
	t.Helper()
	root, err := pwkmessage.OpenEventBatch(frame, &verifyLimits)
	require.NoError(t, err)
	return root.ID
}

func openPWKAttachmentID(t testing.TB, frame []byte) func() uint64 {
	t.Helper()
	root, err := pwkmessage.OpenAttachment(frame, &verifyLimits)
	require.NoError(t, err)
	return root.ID
}

func projectPWKReadingID(frame []byte) (uint64, error) {
	section, err := pwkmessage.OpenReadingSection(frame, pwkmessage.RootReadingSectionID, &verifyLimits)
	if err != nil {
		return 0, err
	}
	root, ok := section.ReadingAt(0)
	if !ok {
		return 0, wire.ErrBoundsViolation
	}
	return root.ID(), nil
}

func projectPWKBatchID(frame []byte) (uint64, error) {
	section, err := pwkmessage.OpenEventBatchSection(frame, pwkmessage.RootEventBatchSectionID, &verifyLimits)
	if err != nil {
		return 0, err
	}
	root, ok := section.EventBatchAt(0)
	if !ok {
		return 0, wire.ErrBoundsViolation
	}
	return root.ID(), nil
}

func projectPWKAttachmentID(frame []byte) (uint64, error) {
	section, err := pwkmessage.OpenAttachmentSection(frame, pwkmessage.RootAttachmentSectionID, &verifyLimits)
	if err != nil {
		return 0, err
	}
	root, ok := section.AttachmentAt(0)
	if !ok {
		return 0, wire.ErrBoundsViolation
	}
	return root.ID(), nil
}
