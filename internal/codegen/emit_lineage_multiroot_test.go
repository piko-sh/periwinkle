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

package codegen

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	"piko.sh/periwinkle/internal/schema"
)

const (
	multiRootLineageV1 = `package telemetry_lineage_pwk

schema telemetry

@root
type Event record {
	ID   uint64
	Name string
}

@root
type Metric record {
	Key   string
	Value int64
}
`
	multiRootLineageV2 = `package telemetry_lineage_pwk

schema telemetry

@root
type Event record {
	ID    uint64
	Name  string
	Level uint32
}

@root
type Metric record {
	Key   string
	Value int64
	Unit  string
}

@root
type Audit record {
	Actor string
}
`
	multiRootLineageRuntimeTest = `package telemetry_lineage_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

type eventUpcaster struct{}

func (eventUpcaster) UpcastV1ToV2(previous EventV1) (EventV2, error) {
	return EventV2{ID: previous.ID, Name: previous.Name, Level: 99}, nil
}

type metricUpcaster struct{}

func (metricUpcaster) UpcastV1ToV2(previous MetricV1) (MetricV2, error) {
	return MetricV2{Key: previous.Key, Value: previous.Value, Unit: "percent"}, nil
}

func TestMultiRootLineageDispatchAndUpcast(t *testing.T) {
	eventFrame, err := EncodeEventV1(nil, &EventV1{ID: 7, Name: "boot"})
	if err != nil {
		t.Fatalf("EncodeEventV1: %v", err)
	}
	metricFrame, err := EncodeMetricV1(nil, &MetricV1{Key: "cpu", Value: 42})
	if err != nil {
		t.Fatalf("EncodeMetricV1: %v", err)
	}
	auditFrame, err := EncodeAudit(nil, &Audit{Actor: "admin"})
	if err != nil {
		t.Fatalf("EncodeAudit: %v", err)
	}

	// Revision detection at schema level works for any root.
	revision, header, err := DetectTelemetryRevision(eventFrame, nil)
	if err != nil || revision != TelemetryRevisionV1 || header.RootSectionID != RootEventV1SectionID {
		t.Fatalf("DetectTelemetryRevision(event) = (%v, %d, %v)", revision, header.RootSectionID, err)
	}

	// A MetricV1 frame passed to the Event functions fails with ErrInvalidDirectory.
	if _, _, err := DetectEventRevision(metricFrame, nil); !errors.Is(err, wire.ErrInvalidDirectory) {
		t.Fatalf("DetectEventRevision(metric) = %v, want ErrInvalidDirectory", err)
	}
	if err := VerifyEvent(metricFrame, nil); !errors.Is(err, wire.ErrInvalidDirectory) {
		t.Fatalf("VerifyEvent(metric) = %v, want ErrInvalidDirectory", err)
	}
	if _, err := DecodeEventWithUpcaster(metricFrame, nil, eventUpcaster{}); !errors.Is(err, wire.ErrInvalidDirectory) {
		t.Fatalf("DecodeEventWithUpcaster(metric) = %v, want ErrInvalidDirectory", err)
	}
	if _, err := InspectEventJSON(metricFrame, nil); !errors.Is(err, wire.ErrInvalidDirectory) {
		t.Fatalf("InspectEventJSON(metric) = %v, want ErrInvalidDirectory", err)
	}
	if _, err := DigestEventFrame(metricFrame, nil, nil); !errors.Is(err, wire.ErrInvalidDirectory) {
		t.Fatalf("DigestEventFrame(metric) = %v, want ErrInvalidDirectory", err)
	}

	// Upcast V1 to V2 for both Event and Metric independently.
	event, err := DecodeEventWithUpcaster(eventFrame, nil, eventUpcaster{})
	if err != nil || event.ID != 7 || event.Name != "boot" || event.Level != 99 {
		t.Fatalf("DecodeEventWithUpcaster = (%+v, %v)", event, err)
	}
	eventView, err := OpenEventWithUpcaster(eventFrame, nil, eventUpcaster{})
	if err != nil || eventView.Level() != 99 {
		t.Fatalf("OpenEventWithUpcaster = (%v, %v)", eventView.Level(), err)
	}
	metric, err := DecodeMetricWithUpcaster(metricFrame, nil, metricUpcaster{})
	if err != nil || metric.Key != "cpu" || metric.Value != 42 || metric.Unit != "percent" {
		t.Fatalf("DecodeMetricWithUpcaster = (%+v, %v)", metric, err)
	}

	// The Audit root exists only in V2 and still works through detection, inspection and digests.
	revision, _, err = DetectAuditRevision(auditFrame, nil)
	if err != nil || revision != TelemetryRevisionV2 {
		t.Fatalf("DetectAuditRevision = (%v, %v)", revision, err)
	}
	if _, err := InspectAuditJSON(auditFrame, nil); err != nil {
		t.Fatalf("InspectAuditJSON: %v", err)
	}
	if _, err := DigestAuditFrame(auditFrame, nil, nil); err != nil {
		t.Fatalf("DigestAuditFrame: %v", err)
	}
}
`
	singleRootLineageV1 = `package telemetry_lineage_pwk

schema telemetry

@root
type Event record {
	ID   uint64
	Name string
}
`
	growingRootLineageRuntimeTest = `package telemetry_lineage_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

type eventUpcaster struct{}

func (eventUpcaster) UpcastV1ToV2(previous EventV1) (EventV2, error) {
	return EventV2{ID: previous.ID, Name: previous.Name, Level: 5}, nil
}

func TestSingleRootRevisionJoinsMultiRootLineage(t *testing.T) {
	eventFrame, err := EncodeEventV1(nil, &EventV1{ID: 3, Name: "start"})
	if err != nil {
		t.Fatalf("EncodeEventV1: %v", err)
	}
	metricFrame, err := EncodeMetric(nil, &Metric{Key: "cpu", Value: 1, Unit: "percent"})
	if err != nil {
		t.Fatalf("EncodeMetric: %v", err)
	}

	revision, _, err := DetectEventRevision(eventFrame, nil)
	if err != nil || revision != TelemetryRevisionV1 {
		t.Fatalf("DetectEventRevision(event) = (%v, %v)", revision, err)
	}
	if err := VerifyEvent(eventFrame, nil); err != nil {
		t.Fatalf("VerifyEvent(event): %v", err)
	}
	if err := VerifyEvent(metricFrame, nil); !errors.Is(err, wire.ErrInvalidDirectory) {
		t.Fatalf("VerifyEvent(metric) = %v, want ErrInvalidDirectory", err)
	}
	if _, _, err := DetectMetricRevision(eventFrame, nil); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("DetectMetricRevision(event V1) = %v, want ErrSchemaMismatch", err)
	}
	event, err := DecodeEventWithUpcaster(eventFrame, nil, eventUpcaster{})
	if err != nil || event.ID != 3 || event.Level != 5 {
		t.Fatalf("DecodeEventWithUpcaster = (%+v, %v)", event, err)
	}
}

func TestMultiRootVerifyDetailedReportsChecksumPhase(t *testing.T) {
	frame, err := EncodeEventWithOptions(nil, &Event{ID: 9, Name: "check"}, wire.EncodeOptions{Checksum: true})
	if err != nil {
		t.Fatalf("EncodeEventWithOptions: %v", err)
	}
	frame[len(frame)-1] ^= 0xff
	diagnostic, err := VerifyEventDetailed(frame, nil)
	if !errors.Is(err, wire.ErrChecksumMismatch) {
		t.Fatalf("VerifyEventDetailed = %v, want ErrChecksumMismatch", err)
	}
	if diagnostic.Phase != wire.PhaseChecksum {
		t.Fatalf("diagnostic phase = %v, want PhaseChecksum", diagnostic.Phase)
	}
}
`
)

func TestGeneratedMultiRootLineageDispatchAndUpcast(t *testing.T) {
	t.Parallel()
	revisions := []schema.LineageRevision{
		{Version: 1, Schema: parseAndVetInline(t, multiRootLineageV1)},
		{Version: 2, Schema: parseAndVetInline(t, multiRootLineageV2)},
	}
	diagnostics := compatibility.VetLineage(revisions, compatibility.WithLineageEmitJSONInspect(true), compatibility.WithLineageEmitDigest(true))
	for _, diagnostic := range diagnostics {
		require.NotEqual(t, schema.SeverityError, diagnostic.Severity, "unexpected lineage error: %s", diagnostic.String())
	}

	files, err := generateLineage(revisions, Options{EmitJSONInspect: true, EmitDigest: true, EmitTests: true})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, directory, "telemetrylineage", files)
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "multiroot_lineage_runtime_test.go"), []byte(multiRootLineageRuntimeTest), 0o600))
	runGoTest(t, directory, "./...")
}

func TestGeneratedLineageWithRootAddedToSingleRootRevision(t *testing.T) {
	t.Parallel()
	revisions := []schema.LineageRevision{
		{Version: 1, Schema: parseAndVetInline(t, singleRootLineageV1)},
		{Version: 2, Schema: parseAndVetInline(t, multiRootLineageV2)},
	}
	files, err := generateLineage(revisions, Options{EmitTests: true})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, directory, "growinglineage", files)
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "growing_lineage_runtime_test.go"), []byte(growingRootLineageRuntimeTest), 0o600))
	runGoTest(t, directory, "./...")
}

func TestGenerateLineageRejectsRootMissingFromLatest(t *testing.T) {
	t.Parallel()
	revisions := []schema.LineageRevision{
		{Version: 1, Schema: parseAndVetInline(t, multiRootLineageV2)},
		{Version: 2, Schema: parseAndVetInline(t, multiRootLineageV1)},
	}
	files, err := generateLineage(revisions, Options{})
	require.ErrorIs(t, err, errInvalidRevision)
	assert.ErrorContains(t, err, `root "Audit" is missing from latest revision V2`)
	assert.Empty(t, files)
}

func TestCheckLineageRootsKeptAcceptsAddedRoots(t *testing.T) {
	t.Parallel()
	revisions := []schema.LineageRevision{
		{Version: 1, Schema: parseAndVetInline(t, singleRootLineageV1)},
		{Version: 2, Schema: parseAndVetInline(t, multiRootLineageV2)},
	}
	require.NoError(t, checkLineageRootsKept(revisions))
}

func TestMultiRootLineageAccepted(t *testing.T) {
	t.Parallel()
	definition := loadMultiRootFixture(t, multiRootTelemetryFixture)
	files, err := generateLineage([]schema.LineageRevision{{Version: 1, Schema: definition}}, Options{})
	require.NoError(t, err)
	names := make([]string, 0, len(files))
	for _, file := range files {
		names = append(names, file.Name)
	}
	assert.Contains(t, names, "telemetry_lineage_pwk.go")
	for _, file := range files {
		if file.Name != "telemetry_lineage_pwk.go" {
			continue
		}
		assert.Contains(t, string(file.Content), "func DetectTelemetryRevision(")
		assert.Contains(t, string(file.Content), "func VerifyIngestAckDetailed(")
		assert.Contains(t, string(file.Content), "header.RootSectionID != RootIngestAckV1SectionID")
	}
}

func TestWithRevisionRootRecordsMissingRoot(t *testing.T) {
	t.Parallel()
	revisions := []schema.LineageRevision{
		{Version: 1, Schema: parseAndVetInline(t, multiRootLineageV1)},
		{Version: 2, Schema: parseAndVetInline(t, multiRootLineageV2)},
	}
	plan, err := prepareLineageInputs(t.Context(), revisions, Options{})
	require.NoError(t, err)
	_, coordinator, err := emitLineageRevisionFiles(t.Context(), plan, Options{})
	require.NoError(t, err)

	called := false
	coordinator.withRevisionRoot(0, "Audit", func(*emitter) { called = true })
	assert.False(t, called)
	require.ErrorIs(t, coordinator.err, errInvalidRevision)

	targets := coordinator.rootTargets()
	require.Len(t, targets, 3)
	assert.Equal(t, []int{0, 1}, targets[0].revisionIndices)
	assert.Equal(t, []int{1}, targets[2].revisionIndices)
	assert.Equal(t, "_Audit", targets[2].qualifier)
}
