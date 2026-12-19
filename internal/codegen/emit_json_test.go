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

	"github.com/stretchr/testify/require"
)

const (
	jsonSaltTests = `package mapvalues_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestInspectRejectsExtraSalts(t *testing.T) {
	frame, err := EncodeDoc(nil, &Doc{})
	if err != nil {
		t.Fatalf("EncodeDoc: %v", err)
	}
	if _, err := InspectDocJSON(frame, nil); err != nil {
		t.Fatalf("InspectDocJSON without a salt: %v", err)
	}
	if _, err := InspectDocJSON(frame, nil, []byte("a"), []byte("b")); !errors.Is(err, wire.ErrInvalidValue) {
		t.Fatalf("InspectDocJSON with two salts gave %v", err)
	}
	if _, err := AppendInspectDocJSON(nil, frame, nil, 0, nil, nil); !errors.Is(err, wire.ErrInvalidValue) {
		t.Fatalf("AppendInspectDocJSON with two salts gave %v", err)
	}
}
`
	dynamicValueJSONTest = `package dynval_pwk

import (
	"bytes"
	"strings"
	"testing"

	"piko.sh/periwinkle"
)

func TestDynamicValueJSON(t *testing.T) {
	input := sampleEnvelope()
	frame, err := EncodeEnvelope(nil, &input)
	if err != nil {
		t.Fatalf("EncodeEnvelope: %v", err)
	}
	generated, err := InspectEnvelopeJSON(frame, nil)
	if err != nil {
		t.Fatalf("InspectEnvelopeJSON: %v", err)
	}
	text := string(generated)
	for _, want := range []string{
		"\"flag\":true",
		"\"neg\":-7",
		"\"pos\":99",
		"\"msg\":\"hello\"",
		"\"empty\":null",
		"\"Optional\":null",
		"\"inner\":\"ok\"",
	} {
		if !strings.Contains(text, want) {
			t.Fatalf("JSON %s is missing %s", text, want)
		}
	}
	parsed, err := periwinkle.Parse([]byte(dynamicValueSchemaSource))
	if err != nil {
		t.Fatalf("periwinkle.Parse: %v", err)
	}
	runtime, err := periwinkle.InspectJSON(parsed, frame, nil, 0)
	if err != nil {
		t.Fatalf("periwinkle.InspectJSON: %v", err)
	}
	if !bytes.Equal(runtime, generated) {
		t.Fatalf("runtime JSON differs:\nruntime:   %s\ngenerated: %s", runtime, generated)
	}
}
`
)

func TestGeneratedJSONInspectorsRejectExtraSalts(t *testing.T) {
	t.Parallel()
	definition := parseAndVetInline(t, mapValueViewSchema)
	files, err := generate(definition, Options{EmitJSONInspect: true})
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	generated := writeGeneratedPackage(t, directory, definition.Package, files)
	require.NoError(t, os.WriteFile(filepath.Join(generated, "json_salt_test.go"), []byte(jsonSaltTests), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
}

func TestGeneratedJSONRendersDynamicValues(t *testing.T) {
	t.Parallel()
	runtimeTest := dynamicValueJSONTest + "\nconst dynamicValueSchemaSource = `" + dynamicValueSchema + "`\n"
	directory := writeDynamicValuePackage(t, Options{EmitJSONInspect: true}, "json_runtime_test.go", runtimeTest)
	runGoTest(t, directory, "./...")
}
