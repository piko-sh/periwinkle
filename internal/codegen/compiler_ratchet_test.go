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
	"runtime"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

func TestCompilerRatchetMultiRootBenchSchema(t *testing.T) {
	if testing.Short() || runtime.GOOS == "wasip1" || runtime.GOOS == "js" {
		t.Skip("compiler ratchet runs on native builds")
	}

	schemaPath := filepath.Join("..", "..", "tests", "bench", "schema", "messages.pwk")
	source, err := os.ReadFile(schemaPath)
	require.NoError(t, err)

	definition, diagnostics := parser.Parse("messages.pwk", source)
	require.Empty(t, diagnostics)
	resolveDiagnostics, err := schema.ResolveContext(t.Context(), definition)
	require.NoError(t, err)
	require.Empty(t, resolveDiagnostics)

	files, err := generate(definition, Options{EmitTests: false})
	require.NoError(t, err)

	moduleDirectory := createTempConsumerModule(t)
	writeGeneratedPackage(t, moduleDirectory, definition.Package, files)

	inlineSymbols := []string{
		"ReadingView.ID",
		"ReadingView.Sensor",
		"ReadingView.Timestamp",
		"ReadingView.Value",
		"ReadingView.Active",
		"ReadingView.Decode",
		"ReadingView.DecodeInto",
		"OpenReadingTrusted",
		"OpenEventBatchTrusted",
		"OpenAttachmentTrusted",
		"(*EventBatchView).ID",
		"(*EventBatchView).EventsLen",
		"(*EventBatchView).EventsAt",
		"(*EventBatchView).StringBytes",
		"EventView.LatencyMicros",
		"EventView.Status",
		"EventView.ServiceReference",
		"EventView.OperationReference",
		"EventView.ServiceBytes",
		"EventView.OperationBytes",
		"(*AttachmentView).ID",
		"(*AttachmentView).ContentTypeReference",
		"(*AttachmentView).ContentTypeBytes",
		"(*AttachmentView).DataReference",
		"(*AttachmentView).Data",
		"(*AttachmentView).StringBytes",
		"(*AttachmentView).BlobBytes",
		"(*pwkDocument).StringBytes",
		"(*pwkDocument).BlobBytes",
		"(*pwkDocument).pwkDecodeString",
		"(*pwkDocument).pwkDecodeBlob",
	}
	bceMethods := []string{
		"ReadingView.ID",
		"ReadingView.Sensor",
		"ReadingView.Timestamp",
		"ReadingView.Value",
		"ReadingView.Active",
		"EventView.LatencyMicros",
		"EventView.Status",
		"EventView.ServiceReference",
		"EventView.OperationReference",
	}

	for _, buildMode := range []struct {
		name string
		args []string
	}{
		{name: "default", args: []string{"build", "-gcflags=-m=2 -d=ssa/check_bce/debug=1", "./" + definition.Package}},
		{name: "safe", args: []string{"build", "-tags", "safe", "-gcflags=-m=2 -d=ssa/check_bce/debug=1", "./" + definition.Package}},
	} {
		t.Run(buildMode.name, func(t *testing.T) {
			output := runGoCommand(t, moduleDirectory, buildMode.args...)
			assertInlineCosts(t, output, inlineSymbols)
			assertNoBoundsChecks(t, filepath.Join(moduleDirectory, definition.Package), "messages_pwk.go", output, bceMethods)
		})
	}
}
