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
	"fmt"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/tests/bench/internal/benchdoc"
)

func TestReport(t *testing.T) {
	var output strings.Builder
	require.NoError(t, report(strings.NewReader(completeRun()), &output))
	tables := strings.Split(strings.TrimSpace(output.String()), "\n\n")
	require.Len(t, tables, 7, "report tables")
	for index, want := range []struct {
		heading string
		row     string
		rows    int
	}{
		{"| Workload | Format | Wire bytes | Encode | Decode | Open + ID | Opened ID |",
			"| Sensor reading | Periwinkle | 12,345 | 102 / 1,234 / 2 | 102 / 0 / 0 | 102 / 0 / 0 | 102 / 0 / 0 |", 16},
		{"| Workload | Compatible | Strict | Compatible + CRC32C |",
			"| Sensor reading | 102 | 102 | 102 |", 4},
		{"| Workload | Periwinkle trusted | FlatBuffers trusted | Periwinkle section | Protobuf wire scan |",
			"| Sensor reading | 102 | 102 | 102 | 102 |", 4},
		{"| Workload | Wire bytes | Encode |", "| Repeated text | 12,345 | 102 / 1,234 / 2 |", 2},
		{"| Format | Fresh encode | Reused encode |", "| Periwinkle | 102 / 1,234 / 2 | 102 / 0 / 0 |", 4},
		{"| Format | Fresh decode | Reuse, same type | Reuse, changed type |",
			"| Periwinkle | 102 / 0 / 0 | 102 / 0 / 0 | 102 / 24 / 1 |", 4},
		{"| Format | Fresh encode | Reused encode | Fresh decode | Reused decode |",
			"| Periwinkle | 102 / 512 / 64 | 102 / 8 / 1 | 102 / 768 / 128 | 102 / 12 / 3 |", 1},
	} {
		lines := strings.Split(tables[index], "\n")
		if !assert.Len(t, lines, want.rows+2, "table %d rows:\n%s", index+1, tables[index]) {
			continue
		}
		assert.Equal(t, want.heading, lines[0], "table %d heading", index+1)
		assert.Equal(t, want.row, lines[2], "table %d first row", index+1)
	}
}

func TestReportWireSize(t *testing.T) {
	timings, sizes := completeRun(), sizeRun()
	for _, input := range []string{timings + sizes, timings + sizes + timings + sizes, timings + timings + sizes} {
		var output strings.Builder
		require.NoError(t, report(strings.NewReader(input), &output))
		require.True(t, strings.HasPrefix(output.String(), "| Workload | Format | Raw bytes | Zstd bytes | Encode |"),
			"expected raw and compressed bytes before the unchanged timing results")
		require.Contains(t, output.String(), "| Sensor reading | Periwinkle | 12,345 | 13,000 | 102 / 1,234 / 2 |",
			"expected raw and compressed bytes before the unchanged timing results")
	}
}

func sizeRun() string {
	var input strings.Builder
	for _, workload := range benchdoc.Workloads {
		for _, format := range benchdoc.Formats {
			fmt.Fprintf(&input, "BenchmarkWireSize/%s/%s 1 12345 wire-B 13000 zstd-B\n", workload.Name, format.Name)
		}
	}
	return input.String()
}

func TestReportRepeatedRuns(t *testing.T) {
	first := completeRun()
	second := strings.ReplaceAll(first, " 1 ns/op", " 999 ns/op")
	var output strings.Builder
	require.NoError(t, report(strings.NewReader(first+second), &output))
	require.Contains(t, output.String(), "| Sensor reading | 103 | 103 | 103 |", "expected a median of 103 ns across 16 samples")
}

func TestReportWithoutReuse(t *testing.T) {
	for _, operation := range []string{"Encode", "Decode"} {
		input, _, _ := strings.Cut(completeRun(), "BenchmarkAttachment"+operation+"Reuse/")
		var output strings.Builder
		require.NoError(t, report(strings.NewReader(input), &output))
		require.NotContains(t, output.String(), "Reuse, same type", "unexpected decode reuse table when samples stop before %s", operation)
		require.Equal(t, operation == "Decode", strings.Contains(output.String(), "Reused encode"),
			"unexpected encode reuse table when samples stop before %s", operation)
	}
}

func TestReportRejectsInvalidRuns(t *testing.T) {
	input := completeRun()
	sizes := sizeRun()
	firstSize, otherSizes, _ := strings.Cut(sizes, "\n")
	withoutReuse, _, _ := strings.Cut(input, "BenchmarkAttachmentEncodeReuse/")
	_, incomplete, _ := strings.Cut(input, "\n")
	_, incomplete, _ = strings.Cut(incomplete, "\n")
	for _, test := range []struct {
		name string
		run  string
		want string
	}{
		{"failure", input + "FAIL\n", "benchmark run failed"},
		{"incomplete", incomplete, "got 7"},
		{"unequal counts", input + withoutReuse, "unequal sample counts"},
		{"missing benchmark", "goos: linux\n", "missing benchmark"},
		{"changing size", strings.Replace(input, "12345 wire-B", "100 wire-B", 1), "wire size changed"},
		{"missing size row", input + otherSizes, "missing benchmark BenchmarkWireSize/Reading/Periwinkle"},
		{"extra size row", input + sizes + "BenchmarkWireSize/Extra 1 10 wire-B 11 zstd-B\n", "expected 16 wire size benchmarks"},
		{"unequal size counts", input + sizes + firstSize, "unequal wire size sample counts"},
		{"raw mismatch", input + strings.Replace(sizes, "12345 wire-B", "100 wire-B", 1), "raw size differs"},
		{"changing zstd", input + sizes + strings.Replace(sizes, "13000", "100", 1), "zstd-B wire size changed"},
		{"missing raw", strings.Replace(sizes, "12345 wire-B", "", 1), "missing the wire-B metric"},
		{"missing zstd", strings.Replace(sizes, "13000 zstd-B", "", 1), "missing the zstd-B metric"},
		{"duplicate zstd", firstSize + " 13 zstd-B", "repeats the zstd-B metric"},
		{"empty zstd", strings.Replace(firstSize, "13000", "0", 1), "invalid zstd-B byte count"},
		{"fractional raw", strings.Replace(firstSize, "12345", "1.25", 1), "invalid wire-B byte count"},
		{"invalid zstd", strings.Replace(firstSize, "13000", "bogus", 1), "invalid zstd-B value"},
		{"reuse size", strings.ReplaceAll(input, "12345 wire-B 0 B/op", "12347 wire-B 0 B/op"), "changed wire size with buffer reuse"},
		{"missing reuse size", strings.ReplaceAll(input, "12345 wire-B 0 B/op", "0 B/op"), "missing the wire-B metric"},
		{"partial reuse", strings.ReplaceAll(input, "BenchmarkAttachmentEncodeReuse/Protobuf", "Omitted"), "missing benchmark"},
		{"partial growth", strings.ReplaceAll(input, "BenchmarkAttachmentGrowth/Decode/Fresh", "Omitted"), "missing benchmark"},
		{"missing type change", strings.ReplaceAll(input, "BenchmarkAttachmentDecodeReuse/Protobuf/ChangedContentType", "Omitted"), "missing benchmark"},
		{"missing same type", strings.ReplaceAll(input, "BenchmarkAttachmentDecodeReuse/Periwinkle/SameContentType", "Omitted"), "missing benchmark"},
		{"missing size", strings.ReplaceAll(input, " 12345 wire-B", ""), "missing the wire-B metric"},
		{"heap cost", strings.ReplaceAll(input, "0 B/op 0 allocs/op", "1 B/op 1 allocs/op"), "nonzero heap costs"},
		{"bad record", "BenchmarkBroken 1 100 ns/op 0\n", "metric pairs"},
		{"bad count", "BenchmarkBroken -1 100 ns/op\n", "invalid iteration count"},
		{"bad metric", "BenchmarkBroken 1 NaN ns/op 0 B/op 0 allocs/op\n", "invalid ns/op value"},
		{"missing metric", "BenchmarkBroken 1 100 ns/op 0 B/op\n", "missing the allocs/op metric"},
		{"repeated metric", "BenchmarkBroken 1 100 ns/op 200 ns/op 0 B/op 0 allocs/op\n", "repeats the ns/op metric"},
	} {
		t.Run(test.name, func(t *testing.T) {
			var output strings.Builder
			err := report(strings.NewReader(test.run), &output)
			require.ErrorContains(t, err, test.want)
			require.Empty(t, output.String(), "want an empty report")
		})
	}
}

func TestElapsed(t *testing.T) {
	for _, test := range []struct {
		ns   float64
		want string
	}{
		{1.125, "1.12"},
		{1.375, "1.38"},
		{11.25, "11.2"},
		{99.99, "100.0"},
		{1_023.5, "1,024"},
	} {
		assert.Equal(t, test.want, (measurement{"ns/op": test.ns}).elapsed(), "%g formatted", test.ns)
	}
}

func completeRun() string {
	var input strings.Builder
	input.WriteString("goos: linux\n")
	add := func(name string, metrics string) {
		for _, ns := range []int{901, 1, 16, 102, 103, 104, 101, 110} {
			fmt.Fprintf(&input, "%s 1 %d ns/op %s\n", name, ns, metrics)
		}
	}
	for _, workload := range []string{"Reading", "EventBatch", "DistinctBatch", "Attachment"} {
		prefix := "BenchmarkSerialisation/" + workload + "/"
		for _, format := range []string{"Periwinkle", "Protobuf", "FlatBuffers", "CapnProto"} {
			add(prefix+format+"/Encode", "12345 wire-B 1234.5 B/op 2.5 allocs/op")
			for _, operation := range []string{"Decode", "OpenAndReadID", "ReadOpenedID"} {
				add(prefix+format+"/"+operation, "0 B/op 0 allocs/op")
			}
		}
		for _, operation := range []string{"Periwinkle/TrustedID", "Periwinkle/ProjectID", "Protobuf/ProjectID"} {
			add(prefix+operation, "0 B/op 0 allocs/op")
		}
		for _, mode := range []string{"Compatible", "Strict", "CRC32C"} {
			add("BenchmarkVerification/"+workload+"/"+mode, "0 B/op 0 allocs/op")
		}
	}
	for _, workload := range []string{"EventBatch", "DistinctBatch"} {
		add("BenchmarkFlatBuffersUnshared/"+workload, "12345 wire-B 1234.5 B/op 2.5 allocs/op")
	}
	for _, format := range []string{"Periwinkle", "Protobuf", "FlatBuffers", "CapnProto"} {
		add("BenchmarkAttachmentEncodeReuse/"+format, "12345 wire-B 0 B/op 0 allocs/op")
	}
	for _, format := range []string{"Periwinkle", "Protobuf", "FlatBuffers", "CapnProto"} {
		add("BenchmarkAttachmentDecodeReuse/"+format+"/SameContentType", "0 B/op 0 allocs/op")
		add("BenchmarkAttachmentDecodeReuse/"+format+"/ChangedContentType", "24 B/op 1 allocs/op")
	}
	add("BenchmarkAttachmentGrowth/Encode/Fresh", "512 B/op 64 allocs/op")
	add("BenchmarkAttachmentGrowth/Encode/Reuse", "8 B/op 1 allocs/op")
	add("BenchmarkAttachmentGrowth/Decode/Fresh", "768 B/op 128 allocs/op")
	add("BenchmarkAttachmentGrowth/Decode/Reuse", "12 B/op 3 allocs/op")
	input.WriteString("PASS\n")
	return input.String()
}
