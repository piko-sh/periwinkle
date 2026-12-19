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
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

const (
	frameLimitSchema = `package framelimit_pwk

schema framelimit

@root
type Doc record {
	Name string
	Data value
	Blob []byte
}
`
	frameLimitRuntimeTest = `package framelimit_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestEncodeRejectsFrameAboveMaxBytesBeforeWriting(t *testing.T) {
	input := Doc{Name: "frame", Blob: make([]byte, 4096)}
	limits := wire.DefaultVerifyLimits()
	limits.MaxBytes = 256
	_, err := EncodeDocWithOptions(nil, &input, wire.EncodeOptions{Limits: &limits})
	if !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("EncodeDocWithOptions = %v, want ErrLimitExceeded", err)
	}
	limits.MaxBytes = 0
	if _, err := EncodeDocWithOptions(nil, &input, wire.EncodeOptions{Limits: &limits}); err != nil {
		t.Fatalf("EncodeDocWithOptions without MaxBytes: %v", err)
	}
}
`
)

const (
	defaultLimitsSchema = `package defaultlimits_pwk

schema defaultlimits

emit {
	verify_on_encode_default true
}

@tree
type Node record {
	Name     string
	Children []Node
}

@root
type Doc record {
	Title string
	Root  ?Node
	Data  value
}
`
	defaultLimitsRuntimeTest = `package defaultlimits_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func deepDoc(depth int) *Doc {
	root := &Node{Name: "n"}
	current := root
	for range depth {
		current.Children = []Node{{Name: "n"}}
		current = &current.Children[0]
	}
	return &Doc{Title: "deep", Root: root}
}

func deepValue(depth int) wire.Value {
	value := wire.StringValue("leaf")
	for range depth {
		value = wire.ListValue(value)
	}
	return value
}

func TestPackageDefaultLimitsApplyToEncodersAndOpeners(t *testing.T) {
	t.Cleanup(func() { SetDocDefaultLimits(nil) })
	input := deepDoc(400)
	if _, err := EncodeDoc(nil, input); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("EncodeDoc with standard defaults = %v, want ErrLimitExceeded", err)
	}
	raised := wire.DefaultVerifyLimits(wire.WithMaxDepth(1000))
	frame, err := EncodeDoc(nil, input, wire.WithEncodeLimits(raised))
	if err != nil {
		t.Fatalf("EncodeDoc with raised limits: %v", err)
	}
	if _, err := OpenDoc(frame, nil); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("OpenDoc with standard defaults = %v, want ErrLimitExceeded", err)
	}

	SetDocDefaultLimits(&raised)
	raised.MaxDepth = 1
	if _, err := OpenDoc(frame, nil); err != nil {
		t.Fatalf("OpenDoc with raised package default: %v", err)
	}
	if err := VerifyDoc(frame, nil); err != nil {
		t.Fatalf("VerifyDoc with raised package default: %v", err)
	}
	if _, err := EncodeDoc(nil, input); err != nil {
		t.Fatalf("EncodeDoc with raised package default: %v", err)
	}
	var encoder DocEncoder
	if _, err := encoder.Encode(nil, input); err != nil {
		t.Fatalf("DocEncoder with raised package default: %v", err)
	}
	if _, err := EncodeDoc(nil, &Doc{Data: deepValue(400)}); err != nil {
		t.Fatalf("EncodeDoc of a deep value with raised package default: %v", err)
	}
	if _, err := OpenDocTrustedFull(frame, nil); err != nil {
		t.Fatalf("OpenDocTrustedFull with raised package default: %v", err)
	}
	explicit := wire.DefaultVerifyLimits()
	if _, err := OpenDoc(frame, &explicit); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("OpenDoc with explicit limits = %v, want ErrLimitExceeded", err)
	}
	if _, err := OpenDocTrustedFull(frame, &explicit); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("OpenDocTrustedFull with explicit limits = %v, want ErrLimitExceeded", err)
	}

	SetDocDefaultLimits(nil)
	if _, err := OpenDoc(frame, nil); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("OpenDoc after reset = %v, want ErrLimitExceeded", err)
	}
}

func TestEncoderAddsTheChecksumTheLimitsRequire(t *testing.T) {
	required := wire.DefaultVerifyLimits(wire.WithRequireChecksum(true))
	encoder := NewDocEncoderWithLimits(&required)
	frame, err := encoder.Encode(nil, &Doc{Title: "sealed"})
	if err != nil {
		t.Fatalf("Encode with RequireChecksum: %v", err)
	}
	header, err := OpenDocHeader(frame, &required)
	if err != nil {
		t.Fatalf("OpenDocHeader: %v", err)
	}
	if header.Flags&wire.FlagHasChecksum == 0 {
		t.Fatal("frame has no checksum")
	}
	if _, err := EncodeDocWithOptions(nil, &Doc{}, DocEncodeOptions(required)); err != nil {
		t.Fatalf("EncodeDocWithOptions(DocEncodeOptions): %v", err)
	}
}

func TestTrustedFullChecksIdentity(t *testing.T) {
	frame, err := EncodeDoc(nil, &Doc{Title: "salted"}, wire.WithFingerprintSalt([]byte("tenant")))
	if err != nil {
		t.Fatalf("EncodeDoc: %v", err)
	}
	if _, err := OpenDocTrustedFull(frame, nil); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("OpenDocTrustedFull of a salted frame = %v, want ErrSchemaMismatch", err)
	}
	if _, err := OpenDocTrustedFullSkipIdentity(frame, nil); err != nil {
		t.Fatalf("OpenDocTrustedFullSkipIdentity: %v", err)
	}
}
`
)

func TestGeneratedPackageDefaultLimits(t *testing.T) {
	t.Parallel()
	files, err := generate(parseAndVetInline(t, defaultLimitsSchema), Options{})
	require.NoError(t, err)
	source := string(generatedFileContent(t, files, "defaultlimits_pwk.go"))
	assert.Contains(t, source, "pwkLimits_Doc                wire.LimitsPreset")
	assert.Contains(t, source, "func SetDocDefaultLimits(limits *wire.VerifyLimits)")
	assert.Contains(t, source, "wire.PrepareEncodeOptions(&options, pwkLimits_Doc.Resolve(e.limits))")

	directory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, directory, "defaultlimits", files)
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "default_limits_runtime_test.go"), []byte(defaultLimitsRuntimeTest), 0o600))
	runGoTest(t, directory, "-count=1", "./...")
}

func TestGeneratedFrameMaxBytesCheck(t *testing.T) {
	t.Parallel()
	files, err := generate(parseAndVetInline(t, frameLimitSchema), Options{})
	require.NoError(t, err)
	source := string(generatedFileContent(t, files, "framelimit_pwk.go"))
	assert.Contains(t, source, "options.Limits != nil && options.Limits.MaxBytes != 0 && totalLength > options.Limits.MaxBytes")
	assert.Less(t, strings.Index(source, "view.maxDepth = limits.MaxDepth"), strings.Index(source, "view.pwkInitValues()"))

	directory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, directory, "framelimit", files)
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "frame_limit_runtime_test.go"), []byte(frameLimitRuntimeTest), 0o600))
	runGoTest(t, directory, "./...")
}

func generatedFileContent(t *testing.T, files []GeneratedFile, name string) []byte {
	t.Helper()
	for _, file := range files {
		if file.Name == name {
			return file.Content
		}
	}
	require.Failf(t, "missing generated file", "%s", name)
	return nil
}
