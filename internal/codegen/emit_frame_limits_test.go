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
