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
	"fmt"
	"math/rand/v2"
	"testing"

	"github.com/stretchr/testify/require"
)

//go:generate bash generate.sh

const (
	localBatchEntries = 512
)

func batchStorage[T any](local []T, count int) []T {
	if count <= len(local) {
		return local[:count]
	}
	return make([]T, count)
}

type reading struct {
	ID        uint64
	Timestamp uint64
	Value     float64
	Sensor    uint32
	Active    bool
}

type event struct {
	Service       string
	Operation     string
	LatencyMicros uint64
	Status        uint32
}

type eventBatch struct {
	ID     uint64
	Events []event
}

type attachment struct {
	ID          uint64
	ContentType string
	Data        []byte
}

type codec[T any] struct {
	name      string
	encode    func(T) ([]byte, error)
	decode    func([]byte) (T, error)
	readID    func([]byte) (uint64, error)
	projectID func([]byte) (uint64, error)
	openID    func(testing.TB, []byte) func() uint64
	trustedID func([]byte) (uint64, error)
}

var (
	readingCodecs = []codec[reading]{
		{"Periwinkle", encodePWKReading, decodePWKReading, readPWKReadingID, projectPWKReadingID, openPWKReadingID, readTrustedPWKReadingID},
		{"Protobuf", encodeProtoReading, decodeProtoReading, readProtoReadingID, projectProtoID, openProtoReadingID, nil},
		{"FlatBuffers", encodeFlatReading, decodeFlatReading, readFlatReadingID, nil, openFlatReadingID, nil},
		{"CapnProto", encodeCapnpReading, decodeCapnpReading, readCapnpReadingID, nil, openCapnpReadingID, nil},
	}
	batchCodecs = []codec[eventBatch]{
		{"Periwinkle", encodePWKBatch, decodePWKBatch, readPWKBatchID, projectPWKBatchID, openPWKBatchID, readTrustedPWKBatchID},
		{"Protobuf", encodeProtoBatch, decodeProtoBatch, readProtoBatchID, projectProtoID, openProtoBatchID, nil},
		{"FlatBuffers", encodeFlatBatch, decodeFlatBatch, readFlatBatchID, nil, openFlatBatchID, nil},
		{"CapnProto", encodeCapnpBatch, decodeCapnpBatch, readCapnpBatchID, nil, openCapnpBatchID, nil},
	}
	attachmentCodecs = []codec[attachment]{
		{"Periwinkle", encodePWKAttachment, decodePWKAttachment, readPWKAttachmentID, projectPWKAttachmentID, openPWKAttachmentID, readTrustedPWKAttachmentID},
		{"Protobuf", encodeProtoAttachment, decodeProtoAttachment, readProtoAttachmentID, projectProtoID, openProtoAttachmentID, nil},
		{"FlatBuffers", encodeFlatAttachment, decodeFlatAttachment, readFlatAttachmentID, nil, openFlatAttachmentID, nil},
		{"CapnProto", encodeCapnpAttachment, decodeCapnpAttachment, readCapnpAttachmentID, nil, openCapnpAttachmentID, nil},
	}
)

func sampleReading() reading {
	return reading{ID: 42, Timestamp: 1_800_000_000_123_456_789, Value: 21.375, Sensor: 7, Active: true}
}

func sampleBatch() eventBatch {
	services := []string{"billing", "catalogue", "gateway", "inventory"}
	operations := []string{"create", "list", "read", "update"}
	events := make([]event, 256)
	for index := range events {
		status := uint32(200)
		if index%17 == 0 {
			status = 503
		}
		events[index] = event{
			Service:       services[index%len(services)],
			Operation:     operations[(index/len(services))%len(operations)],
			LatencyMicros: uint64(500 + index*149%35_000),
			Status:        status,
		}
	}
	return eventBatch{ID: 7301, Events: events}
}

func sampleDistinctBatch() eventBatch {
	batch := sampleBatch()
	for i, item := range batch.Events {
		batch.Events[i].Service = fmt.Sprintf("s%0*d", len(item.Service)-1, i)
		batch.Events[i].Operation = fmt.Sprintf("o%0*d", len(item.Operation)-1, i)
	}
	return batch
}

func sampleAttachment() attachment {
	data := make([]byte, 64<<10)
	random := rand.NewChaCha8([32]byte{42})
	_, _ = random.Read(data)
	return attachment{ID: 900002, ContentType: "application/octet-stream", Data: data}
}

func TestBatchText(t *testing.T) {
	repeated, distinct := sampleBatch(), sampleDistinctBatch()
	names := make(map[string]bool)
	for i, item := range distinct.Events {
		original := repeated.Events[i]
		require.Len(t, item.Service, len(original.Service), "event %d service length", i)
		require.Len(t, item.Operation, len(original.Operation), "event %d operation length", i)
		names[item.Service], names[item.Operation] = true, true
	}
	require.Len(t, names, 2*len(distinct.Events), "distinct batch unique strings")
}

func TestRoundTrip(t *testing.T) {
	read := sampleReading()
	batch := sampleBatch()
	distinct := sampleDistinctBatch()
	blob := sampleAttachment()
	t.Run("Reading", func(t *testing.T) { checkCodecs(t, read, read.ID, readingCodecs) })
	t.Run("EventBatch", func(t *testing.T) { checkCodecs(t, batch, batch.ID, batchCodecs) })
	t.Run("DistinctBatch", func(t *testing.T) { checkCodecs(t, distinct, distinct.ID, batchCodecs) })
	t.Run("Attachment", func(t *testing.T) { checkCodecs(t, blob, blob.ID, attachmentCodecs) })
}

func TestBatchStorage(t *testing.T) {
	for _, size := range []int{0, 1, localBatchEntries, localBatchEntries + 1} {
		t.Run(fmt.Sprint(size), func(t *testing.T) {
			batch := eventBatch{ID: 77, Events: make([]event, size)}
			for i := range batch.Events {
				batch.Events[i] = event{Service: fmt.Sprint(i), Status: 200}
			}
			checkCodecs(t, batch, batch.ID, batchCodecs)
		})
	}
}

func checkCodecs[T any](t *testing.T, value T, id uint64, codecs []codec[T]) {
	t.Helper()
	for _, format := range codecs {
		t.Run(format.name, func(t *testing.T) {
			frame, err := format.encode(value)
			require.NoError(t, err)
			gotID, err := format.readID(frame)
			require.NoError(t, err, "read ID")
			require.Equal(t, id, gotID, "read ID")
			if format.trustedID != nil {
				checkAllocs(t, "TrustedID", 0, func() {
					trustedID, err := format.trustedID(frame)
					require.NoError(t, err, "trusted ID")
					require.True(t, trustedID == gotID, "trusted ID differs from the read ID")
				})
			}
			if format.projectID != nil {
				projected, err := format.projectID(frame)
				require.NoError(t, err, "projected ID")
				require.Equal(t, id, projected, "projected ID")
			}
			read := format.openID(t, frame)
			require.Equal(t, id, read(), "opened ID")
			decoded, err := format.decode(frame)
			require.NoError(t, err)
			clear(frame)
			require.Equal(t, value, decoded, "the detached decoded value differs from the input")
		})
	}
}

func BenchmarkSerialisation(b *testing.B) {
	read := sampleReading()
	batch := sampleBatch()
	distinct := sampleDistinctBatch()
	blob := sampleAttachment()
	b.Run("Reading", func(b *testing.B) { benchmarkCodecs(b, read, read.ID, readingCodecs) })
	b.Run("EventBatch", func(b *testing.B) { benchmarkCodecs(b, batch, batch.ID, batchCodecs) })
	b.Run("DistinctBatch", func(b *testing.B) { benchmarkCodecs(b, distinct, distinct.ID, batchCodecs) })
	b.Run("Attachment", func(b *testing.B) { benchmarkCodecs(b, blob, blob.ID, attachmentCodecs) })
}

func benchmarkCodecs[T any](b *testing.B, value T, id uint64, codecs []codec[T]) {
	b.Helper()
	for _, format := range codecs {
		frame, err := format.encode(value)
		require.NoError(b, err)
		b.Run(format.name, func(b *testing.B) {
			b.Run("Encode", func(b *testing.B) {
				benchmarkEncode(b, value, format.encode)
			})
			b.Run("Decode", func(b *testing.B) {
				b.ReportAllocs()
				var result T
				var err error
				for b.Loop() {
					result, err = format.decode(frame)
					if err != nil {
						b.Fatal(err)
					}
				}
				require.Equal(b, value, result, "decoded value differs from the input")
			})
			b.Run("OpenAndReadID", func(b *testing.B) {
				benchmarkReadID(b, frame, id, format.readID)
			})
			if format.trustedID != nil {
				b.Run("TrustedID", func(b *testing.B) {
					benchmarkReadID(b, frame, id, format.trustedID)
				})
			}
			if format.projectID != nil {
				b.Run("ProjectID", func(b *testing.B) {
					benchmarkReadID(b, frame, id, format.projectID)
				})
			}
			b.Run("ReadOpenedID", func(b *testing.B) {
				read := format.openID(b, frame)
				b.ReportAllocs()
				var result uint64
				for b.Loop() {
					result = read()
				}
				require.Equal(b, id, result, "opened ID")
			})
		})
	}
}

func benchmarkEncode[T any](b *testing.B, value T, encode func(T) ([]byte, error)) {
	b.Helper()
	b.ReportAllocs()
	var result []byte
	var err error
	for b.Loop() {
		result, err = encode(value)
		if err != nil {
			b.Fatal(err)
		}
	}
	b.ReportMetric(float64(len(result)), "wire-B")
}

func benchmarkReadID(b *testing.B, frame []byte, id uint64, read func([]byte) (uint64, error)) {
	b.Helper()
	b.ReportAllocs()
	var result uint64
	var err error
	for b.Loop() {
		result, err = read(frame)
		if err != nil {
			b.Fatal(err)
		}
	}
	require.Equal(b, id, result, "read ID")
}
