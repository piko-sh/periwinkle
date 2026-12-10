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
	"bufio"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"slices"
	"strconv"
	"strings"

	"piko.sh/periwinkle/tests/bench/internal/benchdoc"
)

const (
	// samplesPerRun counts the measurements per benchmark in one run.
	samplesPerRun = 8

	// workloadHeading identifies the fixture in each table.
	workloadHeading = "Workload"

	// elapsedUnit names the timing metric.
	elapsedUnit = "ns/op"

	// heapByteUnit names the allocated bytes metric.
	heapByteUnit = "B/op"

	// allocationUnit names the allocation count metric.
	allocationUnit = "allocs/op"

	// wireByteUnit names the encoded size metric.
	wireByteUnit = "wire-B"

	// zstdByteUnit names the size of one complete Zstandard frame.
	zstdByteUnit = "zstd-B"

	// sizePrefix identifies size measurements collected outside the timed rounds.
	sizePrefix = "BenchmarkWireSize/"

	// missingBenchmarkFormat identifies a measurement absent from the input.
	missingBenchmarkFormat = "missing benchmark %s"
)

// measurement stores a benchmark sample or median by metric unit.
type measurement map[string]float64

// validate checks the metrics for a timed operation or a wire-size measurement.
//
// Takes name (string) which identifies the benchmark.
//
// Returns error which reports a missing metric or an invalid byte count.
func (result measurement) validate(name string) error {
	required := []string{elapsedUnit, heapByteUnit, allocationUnit}
	if strings.HasPrefix(name, sizePrefix) {
		required = []string{wireByteUnit, zstdByteUnit}
	}
	for _, unit := range required {
		if _, exists := result[unit]; !exists {
			return fmt.Errorf("%s is missing the %s metric", name, unit)
		}
	}
	for _, unit := range []string{wireByteUnit, zstdByteUnit} {
		if size, ok := result[unit]; ok && (size == 0 || math.Trunc(size) != size) {
			return fmt.Errorf("%s has an invalid %s byte count", name, unit)
		}
	}
	return nil
}

// checkWireSize compares wire sizes for operations that report one.
//
// Takes name (string) which identifies the reuse benchmark.
// Takes fresh (measurement) which supplies the corresponding fresh result.
//
// Returns error which reports a missing or different wire size.
func (result measurement) checkWireSize(name string, fresh measurement) error {
	expected, sized := fresh[wireByteUnit]
	if !sized {
		return nil
	}
	size, ok := result[wireByteUnit]
	if !ok {
		return fmt.Errorf("%s is missing the wire-B metric", name)
	}
	if size != expected {
		return fmt.Errorf("%s changed wire size with buffer reuse", name)
	}
	return nil
}

// elapsed formats nanoseconds per operation at a precision that suits the duration.
//
// Returns string which gives the elapsed time in nanoseconds per operation.
func (result measurement) elapsed() string {
	const (
		wholeNanosecondsThreshold = 100
		tenthNanosecondsThreshold = 10
	)
	ns := result[elapsedUnit]
	switch {
	case ns >= wholeNanosecondsThreshold:
		return grouped(ns, 0)
	case ns >= tenthNanosecondsThreshold:
		return grouped(ns, 1)
	default:
		return grouped(ns, 2)
	}
}

// summary formats time, allocated bytes and allocation count in one cell.
//
// Returns string which gives ns/op, B/op and allocs/op in that order.
func (result measurement) summary() string {
	return result.elapsed() + " / " + grouped(result[heapByteUnit], 0) + " / " + grouped(result[allocationUnit], 0)
}

// medians stores one measurement per benchmark name.
type medians map[string]measurement

// tables builds the Markdown tables in display order.
//
// Returns []markdownTable which contains rows and headings for the complete report.
// Returns error which reports missing or inconsistent results or omitted heap costs.
func (results medians) tables() ([]markdownTable, error) {
	serialisation, err := results.serialisationTable()
	if err != nil {
		return nil, err
	}
	verification := markdownTable{
		headings:   []string{workloadHeading, "Compatible", "Strict", "Compatible + CRC32C"},
		rows:       make([][]string, 0, len(benchdoc.Workloads)),
		labelCount: 1,
	}
	projection := markdownTable{
		headings:   benchdoc.TrustedHeadings[:],
		rows:       make([][]string, 0, len(benchdoc.Workloads)),
		labelCount: 1,
	}
	unshared := markdownTable{headings: []string{workloadHeading, "Wire bytes", "Encode"}, rows: nil, labelCount: 1}
	for _, workload := range benchdoc.Workloads {
		prefix := "BenchmarkSerialisation/" + workload.Name + "/"
		row, err := results.timeRow(workload.Label, "BenchmarkVerification/"+workload.Name+"/",
			"Compatible", "Strict", "CRC32C")
		if err != nil {
			return nil, err
		}
		verification.rows = append(verification.rows, row)
		row, err = results.timeRow(workload.Label, prefix,
			"Periwinkle/TrustedID", "FlatBuffers/OpenAndReadID", "Periwinkle/ProjectID", "Protobuf/ProjectID")
		if err != nil {
			return nil, err
		}
		projection.rows = append(projection.rows, row)
		if workload.Name == "EventBatch" || workload.Name == "DistinctBatch" {
			benchmark := "BenchmarkFlatBuffersUnshared/" + workload.Name
			size, err := results.wireSize(benchmark)
			if err != nil {
				return nil, err
			}
			unshared.rows = append(unshared.rows, []string{workload.Label, size, results[benchmark].summary()})
		}
	}
	tables := []markdownTable{serialisation, verification, projection, unshared}
	for _, operation := range []string{"Encode", "Decode"} {
		tables, err = results.appendAttachmentReuse(tables, operation)
		if err != nil {
			return nil, err
		}
	}
	return results.appendAttachmentGrowth(tables)
}

// appendAttachmentGrowth adds the batch totals for growing Periwinkle attachments.
//
// Takes tables ([]markdownTable) which holds the preceding tables.
//
// Returns []markdownTable which includes the totals when the run measured growth.
// Returns error which reports an incomplete set of growth measurements.
func (results medians) appendAttachmentGrowth(tables []markdownTable) ([]markdownTable, error) {
	const prefix = "BenchmarkAttachmentGrowth/"
	row := []string{"Periwinkle"}
	var missing string
	for _, path := range []string{"Encode/Fresh", "Encode/Reuse", "Decode/Fresh", "Decode/Reuse"} {
		sample, ok := results[prefix+path]
		if !ok {
			missing = prefix + path
			continue
		}
		row = append(row, sample.summary())
	}
	if len(row) == 1 {
		return tables, nil
	}
	if missing != "" {
		return nil, fmt.Errorf(missingBenchmarkFormat, missing)
	}
	return append(tables, markdownTable{
		headings: benchdoc.AttachmentGrowthHeadings[:], rows: [][]string{row}, labelCount: 1,
	}), nil
}

// appendAttachmentReuse adds a table for an attachment operation measured with reuse.
//
// Takes tables ([]markdownTable) which holds the preceding tables.
// Takes operation (string) which selects Encode or Decode.
//
// Returns []markdownTable which includes the comparison when samples are available.
// Returns error which reports partial results or a change in wire size.
func (results medians) appendAttachmentReuse(tables []markdownTable, operation string) ([]markdownTable, error) {
	prefix := "BenchmarkAttachment" + operation + "Reuse/"
	headings := benchdoc.AttachmentEncodeHeadings[:]
	suffixes := []string{""}
	if operation == "Decode" {
		headings = benchdoc.AttachmentDecodeHeadings[:]
		suffixes = []string{"/SameContentType", "/ChangedContentType"}
	}
	table := markdownTable{headings: headings, rows: nil, labelCount: 1}
	found := false
	var missing string
	for _, format := range benchdoc.Formats {
		fresh := results["BenchmarkSerialisation/Attachment/"+format.Name+"/"+operation]
		row := []string{format.Label, fresh.summary()}
		for _, suffix := range suffixes {
			name := prefix + format.Name + suffix
			cost, ok := results[name]
			if !ok {
				missing = name
				continue
			}
			if err := cost.checkWireSize(name, fresh); err != nil {
				return nil, err
			}
			found = true
			row = append(row, cost.summary())
		}
		table.rows = append(table.rows, row)
	}
	if !found {
		return tables, nil
	}
	if missing != "" {
		return nil, fmt.Errorf(missingBenchmarkFormat, missing)
	}
	return append(tables, table), nil
}

// serialisationTable builds the main timing and wire-size comparison.
//
// Returns markdownTable which contains one row per workload and format.
// Returns error which reports a missing benchmark or wire size.
func (results medians) serialisationTable() (markdownTable, error) {
	sizes := 0
	for name := range results {
		if strings.HasPrefix(name, sizePrefix) {
			sizes++
		}
	}
	withZstd := sizes > 0
	rows := make([][]string, 0, len(benchdoc.Workloads)*len(benchdoc.Formats))
	for _, workload := range benchdoc.Workloads {
		for _, format := range benchdoc.Formats {
			row, err := results.serialisationRow(workload, format, withZstd)
			if err != nil {
				return markdownTable{}, err
			}
			rows = append(rows, row)
		}
	}
	if withZstd && sizes != len(rows) {
		return markdownTable{}, fmt.Errorf("expected %d wire size benchmarks, got %d", len(rows), sizes)
	}
	return markdownTable{headings: benchdoc.ComparisonHeadings(withZstd), rows: rows, labelCount: 2}, nil
}

// serialisationRow formats one workload and serialiser for the main comparison.
//
// Takes workload (benchdoc.Entry) which identifies the input.
// Takes format (benchdoc.Entry) which identifies the serialiser.
// Takes withZstd (bool) which includes the separately measured Zstandard size.
//
// Returns []string which contains one row of the main comparison.
// Returns error which reports missing results or inconsistent raw sizes.
func (results medians) serialisationRow(workload, format benchdoc.Entry, withZstd bool) ([]string, error) {
	key := workload.Name + "/" + format.Name
	prefix := "BenchmarkSerialisation/" + key + "/"
	encodeName := prefix + "Encode"
	size, err := results.wireSize(encodeName)
	if err != nil {
		return nil, err
	}
	row := []string{workload.Label, format.Label, size}
	if withZstd {
		sizes, exists := results[sizePrefix+key]
		if !exists {
			return nil, fmt.Errorf(missingBenchmarkFormat, sizePrefix+key)
		}
		if sizes[wireByteUnit] != results[encodeName][wireByteUnit] {
			return nil, fmt.Errorf("raw size differs from the timed encoding for %s", key)
		}
		row = append(row, grouped(sizes[zstdByteUnit], 0))
	}
	for _, operation := range benchdoc.Operations {
		name := prefix + operation.Name
		result, exists := results[name]
		if !exists {
			return nil, fmt.Errorf(missingBenchmarkFormat, name)
		}
		row = append(row, result.summary())
	}
	return row, nil
}

// timeRow formats one workload's timings when every measurement has zero heap cost.
//
// Takes workload (string) which labels the benchmark input.
// Takes prefix (string) which identifies the benchmark group.
// Takes names (...string) which name the measurements in column order.
//
// Returns []string which contains the workload label and one cell per measurement.
// Returns error which reports missing results or a nonzero heap cost.
func (results medians) timeRow(workload, prefix string, names ...string) ([]string, error) {
	row := []string{workload}
	for _, suffix := range names {
		name := prefix + suffix
		result, exists := results[name]
		if !exists {
			return nil, fmt.Errorf(missingBenchmarkFormat, name)
		}
		if result[heapByteUnit] != 0 || result[allocationUnit] != 0 {
			return nil, fmt.Errorf("%s has nonzero heap costs, which the timing table must include", name)
		}
		row = append(row, result.elapsed())
	}
	return row, nil
}

// wireSize formats the wire byte count for an encoding benchmark.
//
// Takes name (string) which identifies the benchmark.
//
// Returns string which gives the encoded size in bytes.
// Returns error which reports a missing result or wire size.
func (results medians) wireSize(name string) (string, error) {
	result, exists := results[name]
	if !exists {
		return "", fmt.Errorf(missingBenchmarkFormat, name)
	}
	size, exists := result[wireByteUnit]
	if !exists {
		return "", fmt.Errorf("%s is missing the wire-B metric", name)
	}
	return grouped(size, 0), nil
}

// markdownTable holds the content and column alignment for a Markdown table.
type markdownTable struct {
	// headings names the columns in display order.
	headings []string

	// rows holds the formatted cells in display order.
	rows [][]string

	// labelCount counts the leading columns with left-aligned text.
	labelCount int
}

// write appends the formatted table and a blank line.
//
// Takes document (*strings.Builder) which receives the Markdown.
func (table markdownTable) write(document *strings.Builder) {
	writeRow := func(cells []string) {
		document.WriteString("| ")
		document.WriteString(strings.Join(cells, " | "))
		document.WriteString(" |\n")
	}
	writeRow(table.headings)
	alignment := make([]string, len(table.headings))
	for index := range alignment {
		alignment[index] = "---:"
		if index < table.labelCount {
			alignment[index] = "---"
		}
	}
	writeRow(alignment)
	for _, row := range table.rows {
		writeRow(row)
	}
	document.WriteByte('\n')
}

// main reads benchmark output from standard input and writes the report.
func main() {
	if err := report(os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, "report:", err)
		os.Exit(1)
	}
}

// report validates the benchmark samples before writing the Markdown tables.
//
// Takes input (io.Reader) which supplies the Go benchmark output.
// Takes output (io.Writer) which receives the Markdown tables.
//
// Returns error which reports invalid input or a write failure.
func report(input io.Reader, output io.Writer) error {
	results, err := readMedians(input)
	if err != nil {
		return err
	}
	tables, err := results.tables()
	if err != nil {
		return err
	}
	var document strings.Builder
	for _, table := range tables {
		table.write(&document)
	}
	_, err = io.WriteString(output, document.String())
	return err
}

// readMedians pools timed samples and checks that each wire size stays constant.
//
// Each run measures sizes once and collects eight samples per timed operation.
//
// Takes input (io.Reader) which supplies the Go benchmark output.
//
// Returns medians which contains the results by benchmark name.
// Returns error which reports malformed or inconsistent samples or a failed run.
func readMedians(input io.Reader) (medians, error) {
	samples, err := readSamples(input)
	if err != nil {
		return nil, err
	}
	results := make(medians, len(samples))
	var reference string
	count := 0
	sizeCount := 0
	for name, rows := range samples {
		if err := checkStableSizes(name, rows); err != nil {
			return nil, err
		}
		if strings.HasPrefix(name, sizePrefix) {
			if sizeCount != 0 && len(rows) != sizeCount {
				return nil, fmt.Errorf("unequal wire size sample counts for %s", name)
			}
			sizeCount = len(rows)
			results[name] = rows[0]
			continue
		}
		if len(rows)%samplesPerRun != 0 {
			return nil, fmt.Errorf("expected a multiple of %d samples for %s, got %d", samplesPerRun, name, len(rows))
		}
		if count == 0 {
			reference = name
			count = len(rows)
		} else if len(rows) != count {
			return nil, fmt.Errorf("unequal sample counts for %s (%d) and %s (%d)", reference, count, name, len(rows))
		}
		results[name] = medianMetrics(rows)
	}
	return results, nil
}

// checkStableSizes checks that every sample reports the same byte counts.
//
// Takes name (string) which identifies the benchmark.
// Takes rows ([]measurement) which contains at least one sample.
//
// Returns error which reports a changed or missing size.
func checkStableSizes(name string, rows []measurement) error {
	for _, unit := range []string{wireByteUnit, zstdByteUnit} {
		want, present := rows[0][unit]
		for _, row := range rows[1:] {
			if got, ok := row[unit]; got != want || ok != present {
				return fmt.Errorf("%s wire size changed between samples for %s", unit, name)
			}
		}
	}
	return nil
}

// medianMetrics finds the median of each metric across all runs of one benchmark.
//
// Takes rows ([]measurement) which supplies a positive even number of samples.
//
// Returns measurement which holds one median per unit.
func medianMetrics(rows []measurement) measurement {
	result := make(measurement, len(rows[0]))
	values := make([]float64, len(rows))
	middle := len(rows) / 2
	for unit := range rows[0] {
		for index, row := range rows {
			values[index] = row[unit]
		}
		slices.Sort(values)
		result[unit] = values[middle-1]/2 + values[middle]/2
	}
	return result
}

// readSamples groups the measurements by benchmark name.
//
// Takes input (io.Reader) which supplies the Go benchmark output.
//
// Returns map[string][]measurement which contains the samples in input order.
// Returns error which reports a failed run, malformed sample or read failure.
func readSamples(input io.Reader) (map[string][]measurement, error) {
	samples := make(map[string][]measurement)
	scanner := bufio.NewScanner(input)
	for lineNumber := 1; scanner.Scan(); lineNumber++ {
		line := scanner.Text()
		if strings.HasPrefix(line, "FAIL") {
			return nil, fmt.Errorf("line %d: benchmark run failed", lineNumber)
		}
		if !strings.HasPrefix(line, "Benchmark") {
			continue
		}
		name, sample, err := parseSample(line)
		if err != nil {
			return nil, fmt.Errorf("line %d: %w", lineNumber, err)
		}
		samples[name] = append(samples[name], sample)
	}
	if err := scanner.Err(); err != nil {
		return nil, err
	}
	return samples, nil
}

// parseSample reads one benchmark result and its required metrics.
//
// Takes line (string) which contains a benchmark name, count and metrics.
//
// Returns string which is the benchmark name.
// Returns measurement which contains the supported metrics.
// Returns error which reports a missing or invalid field.
func parseSample(line string) (string, measurement, error) {
	fields := strings.Fields(line)
	if len(fields) < 2 || len(fields)%2 != 0 {
		return "", nil, errors.New("expected a benchmark name, iteration count and metric pairs")
	}
	name := fields[0]
	iterations, err := strconv.ParseUint(fields[1], 10, 64)
	if err != nil || iterations == 0 {
		return "", nil, fmt.Errorf("%s has an invalid iteration count %q", name, fields[1])
	}
	result := make(measurement)
	for index := 2; index < len(fields); index += 2 {
		unit := fields[index+1]
		switch unit {
		case elapsedUnit, heapByteUnit, allocationUnit, wireByteUnit, zstdByteUnit:
		default:
			continue
		}
		value, err := strconv.ParseFloat(fields[index], 64)
		if err != nil || math.Signbit(value) || math.IsNaN(value) || math.IsInf(value, 0) {
			return "", nil, fmt.Errorf("%s has an invalid %s value %q", name, unit, fields[index])
		}
		if _, exists := result[unit]; exists {
			return "", nil, fmt.Errorf("%s repeats the %s metric", name, unit)
		}
		result[unit] = value
	}
	if err := result.validate(name); err != nil {
		return "", nil, err
	}
	return name, result, nil
}

// grouped rounds a nonnegative number to the given precision and groups thousands.
//
// Takes value (float64) which supplies the number to format.
// Takes places (int) which sets the digits after the decimal point.
//
// Returns string which has comma separators and uses round-to-even for ties.
func grouped(value float64, places int) string {
	const groupSize = 3
	formatted := strconv.FormatFloat(value, 'f', places, 64)
	end := len(formatted)
	if places != 0 {
		end -= places + 1
	}
	if end <= groupSize {
		return formatted
	}
	first := (end-1)%groupSize + 1
	var result strings.Builder
	result.WriteString(formatted[:first])
	for start := first; start < end; start += groupSize {
		result.WriteByte(',')
		result.WriteString(formatted[start : start+groupSize])
	}
	result.WriteString(formatted[end:])
	return result.String()
}
