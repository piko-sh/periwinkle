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

package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

const (
	probeCLISchemaV1 = `package cli_pwk
schema cli_doc

@root
type Doc record {
	ID   uint64
	Name string
}
`
	probeCLISchemaV2Breaking = `package cli_pwk
schema cli_doc

@root
type Doc record {
	ID   int32
	Name string
}
`
)

var (
	probeCLIArguments = []string{
		"",
		"--bad-flag",
		"-h",
		"PWK1\x00\x01\x02",
		probeCLISchemaV1,
		"../nonexistent.pwk",
	}
)

func expectedLimitExitCode(argument string) int {
	if argument == "-h" {
		return exitSuccess
	}
	return exitUsage
}

func isDocumentedExitCode(code int) bool {
	return code == exitSuccess || code == exitFailure || code == exitUsage || code == exitInternal
}

//rocq:fixture tempdir directory
//rocq:ensures result claim=P-FS-CONFINED,P-FS-ATOMIC,P-LINEAGE-CONFINEMENT
func rhProbeCLIRunNeverPanics(directory string, pick uint8) bool {
	commandIndex := pick % 15
	argumentIndex := (pick / 15) % uint8(len(probeCLIArguments))
	argument := probeCLIArguments[argumentIndex]
	var stdout, stderr bytes.Buffer
	stdin := strings.NewReader(argument)

	switch commandIndex % 15 {
	case 0:
		return run(nil, nil, nil, nil) == exitUsage
	case 1:
		return run([]string{"--help"}, stdin, &stdout, &stderr) == exitSuccess
	case 2:
		return run([]string{"version"}, stdin, &stdout, &stderr) == exitSuccess
	case 3:
		return run([]string{"version", "extra"}, stdin, &stdout, &stderr) == exitUsage
	case 4:
		code := run([]string{"unknown-" + argument}, stdin, &stdout, &stderr)
		return code == exitUsage
	case 5:
		schemaPath := filepath.Join(directory, "doc.pwk")
		if err := os.WriteFile(schemaPath, []byte(probeCLISchemaV1), 0o600); err != nil {
			return false
		}
		outputDirectory := filepath.Join(directory, "gen")
		code := run([]string{"generate", "-out", outputDirectory, schemaPath}, stdin, &stdout, &stderr)
		if code != exitSuccess {
			return false
		}
		checkCode := run([]string{"generate", "-out", outputDirectory, "-check", schemaPath}, stdin, &stdout, &stderr)
		return checkCode == exitSuccess
	case 6:
		code := run([]string{"generate", "-max-bytes", "0", argument}, stdin, &stdout, &stderr)
		return code == expectedLimitExitCode(argument)
	case 7:
		schemaPath := filepath.Join(directory, "doc.pwk")
		if err := os.WriteFile(schemaPath, []byte(probeCLISchemaV1), 0o600); err != nil {
			return false
		}
		code := run([]string{"vet", schemaPath}, stdin, &stdout, &stderr)
		return code == exitSuccess
	case 8:
		schemaPath := filepath.Join(directory, "doc.pwk")
		breakingPath := filepath.Join(directory, "breaking.pwk")
		if err := os.WriteFile(schemaPath, []byte(probeCLISchemaV1), 0o600); err != nil {
			return false
		}
		if err := os.WriteFile(breakingPath, []byte(probeCLISchemaV2Breaking), 0o600); err != nil {
			return false
		}
		sameCode := run([]string{"compatibility", schemaPath, schemaPath}, stdin, &stdout, &stderr)
		breakCode := run([]string{"compatibility", schemaPath, breakingPath}, stdin, &stdout, &stderr)
		return sameCode == exitSuccess && breakCode == exitFailure
	case 9:
		code := run([]string{"fmt"}, stdin, &stdout, &stderr)
		return isDocumentedExitCode(code)
	case 10:
		schemaPath := filepath.Join(directory, "doc.pwk")
		if err := os.WriteFile(schemaPath, []byte(probeCLISchemaV1), 0o600); err != nil {
			return false
		}
		code := run([]string{"fmt", "-w", schemaPath}, stdin, &stdout, &stderr)
		if code != exitSuccess {
			return false
		}
		conflictCode := run([]string{"fmt", "-w", "-check", schemaPath}, stdin, &stdout, &stderr)
		return conflictCode == exitUsage
	case 11:
		code := run([]string{"generate", argument}, stdin, &stdout, &stderr)
		return isDocumentedExitCode(code)
	case 12:
		code := run([]string{"vet", argument}, stdin, &stdout, &stderr)
		return isDocumentedExitCode(code)
	case 13:
		lineageDirectory := filepath.Join(directory, "lineage")
		if err := os.MkdirAll(lineageDirectory, 0o750); err != nil {
			return false
		}
		if err := os.WriteFile(filepath.Join(lineageDirectory, "v1.pwk"), []byte(probeCLISchemaV1), 0o600); err != nil {
			return false
		}
		if err := os.WriteFile(filepath.Join(lineageDirectory, "v2.pwk"), []byte(probeCLISchemaV2Breaking), 0o600); err != nil {
			return false
		}
		if run([]string{"vet", "--lineage", lineageDirectory}, stdin, &stdout, &stderr) != exitSuccess {
			return false
		}
		outputDirectory := filepath.Join(directory, "gen_lineage")
		if run([]string{"generate", "--lineage", "-out", outputDirectory, lineageDirectory}, stdin, &stdout, &stderr) != exitSuccess {
			return false
		}
		return run([]string{"compatibility", "--lineage", lineageDirectory, lineageDirectory}, stdin, &stdout, &stderr) == exitSuccess
	default:
		corruptBinaryPath := filepath.Join(directory, "corrupt.pwkbin")
		if err := os.WriteFile(corruptBinaryPath, []byte(argument), 0o600); err != nil {
			return false
		}
		code := run([]string{"inspect", corruptBinaryPath}, stdin, &stdout, &stderr)
		return isDocumentedExitCode(code)
	}
}

//rocq:ensures result claim=P-FS-CONFINED
//rocq:cost meter(cli_dispatch) <= 2 claim=P-FS-CONFINED
func rhProbeCLIDispatchBudget(pick uint8) bool {
	var stdout, stderr bytes.Buffer
	argument := probeCLIArguments[int(pick)%len(probeCLIArguments)]
	stdin := strings.NewReader(argument)
	switch pick % 5 {
	case 0:
		return run(nil, nil, nil, nil) == exitUsage
	case 1:
		return run([]string{"--help"}, stdin, &stdout, &stderr) == exitSuccess
	case 2:
		return run([]string{"version"}, stdin, &stdout, &stderr) == exitSuccess
	case 3:
		return run([]string{"generate", "-max-bytes", "0", argument}, stdin, &stdout, &stderr) == expectedLimitExitCode(argument)
	default:
		return isDocumentedExitCode(run([]string{"fmt"}, stdin, &stdout, &stderr))
	}
}

func TestRocqProbesCLI(t *testing.T) {
	for pick := range uint8(5) {
		require.True(t, rhProbeCLIDispatchBudget(pick), "budget pick=%d", pick)
	}
	require.Equal(t, exitUsage, run(nil, nil, nil, nil))
	require.Equal(t, exitSuccess, run([]string{"version"}, nil, nil, nil))

	for pick := range uint8(90) {
		directory := t.TempDir()
		require.True(t, rhProbeCLIRunNeverPanics(directory, pick), "pick=%d", pick)
	}
}
