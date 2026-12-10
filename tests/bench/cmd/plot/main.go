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
	"errors"
	"fmt"
	"log"
	"math"
	"os"
	"slices"
	"strconv"
	"strings"

	"piko.sh/periwinkle/tests/bench/internal/benchdoc"
)

// point keeps the exact table label alongside the number used to position it.
type point struct {
	// label gives the displayed measurement.
	label string

	// value sets the bar length or dot position.
	value float64
}

// series groups the results of one comparison by column and format.
type series struct {
	// name identifies the operation.
	name string

	// points holds a row for each measured format in each column.
	points [][len(benchdoc.Formats)]point

	// logScale draws this row as a log-scale dot plot instead of linear bars.
	logScale bool
}

// newSeries reserves columns for a comparison across all formats.
//
// Takes name (string) which labels the comparison.
// Takes columns (int) which counts the measurements per format.
//
// Returns series which has no measurements yet.
func newSeries(name string, columns int) series {
	return series{name: name, points: make([][len(benchdoc.Formats)]point, columns), logScale: false}
}

// comparison groups the measurements from the main benchmark table.
type comparison struct {
	// raw records the number of bytes returned by each encoder.
	raw series

	// zstd records the size of one Zstandard frame per message.
	zstd series

	// times records nanoseconds per operation.
	times [len(benchdoc.Operations)]series

	// heap records allocations and bytes per operation.
	heap [len(benchdoc.Operations)]series
}

// attachmentReuse reads the two reuse tables and checks their fresh results.
//
// Takes benchmarks (string) which contains the benchmark README.
//
// Returns times (series) which compares elapsed times for 64 KiB attachments.
// Returns heap (series) which compares the corresponding allocation counts.
// Returns err (error) which reports malformed tables or inconsistent results.
func (data *comparison) attachmentReuse(benchmarks string) (times, heap series, err error) {
	const attachment = 3
	headings := [][]string{benchdoc.AttachmentEncodeHeadings[:], benchdoc.AttachmentDecodeHeadings[:]}
	columns := len(headings[0]) + len(headings[1]) - 2
	times = newSeries("", columns)
	heap = newSeries("", columns)
	start := 0
	for op, header := range headings {
		rows, err := table(benchmarks, header, len(benchdoc.Formats))
		if err != nil {
			return series{}, series{}, err
		}
		if err := addAttachmentColumns(&times, &heap, start, rows); err != nil {
			return series{}, series{}, err
		}
		if times.points[start] != data.times[op].points[attachment] || heap.points[start] != data.heap[op].points[attachment] {
			return series{}, series{}, fmt.Errorf("attachment results disagree for %s", header[1])
		}
		start += len(header) - 1
	}
	return times, heap, nil
}

// addRow records one format's results for a workload.
//
// Takes index (int) which gives the row's position in the comparison.
// Takes cells ([]string) which holds the labels and measurements.
//
// Returns error which reports unexpected labels or invalid measurements.
func (data *comparison) addRow(index int, cells []string) error {
	const firstOperation = 4
	if len(cells) != firstOperation+len(data.times) {
		return fmt.Errorf("wrong number of cells at row %d", index+1)
	}
	column, row := index/len(benchdoc.Formats), index%len(benchdoc.Formats)
	if cells[0] != benchdoc.Workloads[column].Label || cells[1] != benchdoc.Formats[row].Label {
		return fmt.Errorf("unexpected workload or format at row %d", index+1)
	}
	sizes := [...]*series{&data.raw, &data.zstd}
	for i, label := range cells[2:firstOperation] {
		group := sizes[i]
		size, err := number(label)
		if err != nil || size == 0 || size != math.Trunc(size) {
			return fmt.Errorf("invalid %s wire size %q", group.name, label)
		}
		group.points[column][row] = point{label, size}
	}
	for op, cell := range cells[firstOperation:] {
		elapsed, allocations, err := measurement(cell)
		if err != nil {
			return err
		}
		data.times[op].points[column][row] = elapsed
		data.heap[op].points[column][row] = allocations
	}
	return nil
}

// main updates the benchmark charts embedded in the project README.
func main() {
	if err := run(); err != nil {
		log.Fatal(err)
	}
}

// run reads the published benchmark tables and writes the SVG charts.
//
// Returns error which reports any read, parse or write failure.
func run() (err error) {
	root, err := os.OpenRoot("../..")
	if err != nil {
		return err
	}
	defer func() {
		err = errors.Join(err, root.Close())
	}()
	results, err := root.ReadFile("docs/reference/benchmarks.md")
	if err != nil {
		return err
	}
	benchmarks, err := root.ReadFile("tests/bench/README.md")
	if err != nil {
		return err
	}
	plots, err := charts(string(results), string(benchmarks))
	if err != nil {
		return err
	}
	return writeCharts("../../docs/benchmarks", plots)
}

// writeCharts saves each SVG in the target directory.
//
// Takes target (string) which names the output directory, created when missing.
// Takes plots ([]chart) which holds the figures to render.
//
// Returns error which reports the first directory or file error.
func writeCharts(target string, plots []chart) error {
	const (
		directoryMode = 0o750
		fileMode      = 0o644
	)
	if err := os.MkdirAll(target, directoryMode); err != nil {
		return err
	}
	directory, err := os.OpenRoot(target)
	if err != nil {
		return err
	}
	defer directory.Close()
	for _, plot := range plots {
		if err := directory.WriteFile(plot.file, plot.svg(), fileMode); err != nil {
			return err
		}
	}
	return nil
}

// charts builds the figures from the published benchmark tables.
//
// Takes results (string) which contains the main comparison and trusted ID tables.
// Takes workloads (string) which contains the attachment reuse tables.
//
// Returns []chart which contains the size, time and allocation charts.
// Returns error which reports missing, inconsistent or malformed measurements.
func charts(results, workloads string) ([]chart, error) {
	const openAndReadID = 2
	var data comparison
	data.raw = newSeries("Raw", len(benchdoc.Workloads))
	data.zstd = newSeries("Zstandard", len(benchdoc.Workloads))
	for i, operation := range benchdoc.Operations {
		label := operation.Label
		if label == "Encode" || label == "Decode" {
			label = "Fresh " + strings.ToLower(label)
		}
		data.times[i] = newSeries(label, len(benchdoc.Workloads))
		data.heap[i] = newSeries(label, len(benchdoc.Workloads))
	}
	rows, err := table(results, benchdoc.ComparisonHeadings(true), len(benchdoc.Workloads)*len(benchdoc.Formats))
	if err != nil {
		return nil, err
	}
	for index, cells := range rows {
		if err := data.addRow(index, cells); err != nil {
			return nil, err
		}
	}
	trusted, err := trustedTimes(results, &data.times[openAndReadID])
	if err != nil {
		return nil, err
	}
	logVerifiedOpens(&data.times[openAndReadID])
	reuseTime, reuseHeap, err := data.attachmentReuse(workloads)
	if err != nil {
		return nil, err
	}
	growthTime, growthHeap, err := attachmentGrowth(workloads)
	if err != nil {
		return nil, err
	}
	var allocated []series
	for i := range data.heap {
		if data.heap[i].maximum() > 0 {
			allocated = append(allocated, data.heap[i])
		}
	}
	return []chart{
		{
			file: "wire-size.svg", title: "Wire size",
			subtitle: "Bytes per message before and after Zstandard compression. Both rows share the same scale within each workload.",
			groups:   []series{data.raw, data.zstd}, style: barSize, reuse: nil, growth: nil,
		},
		{
			file: "wall-time.svg", title: "Wall time",
			subtitle: "Median ns/op. Linear bars per panel, except Open + ID on a log scale without FlatBuffers, which trusts its input.",
			groups:   slices.Insert(data.times[:], openAndReadID+1, trusted),
			style:    barTime, reuse: &reuseTime, growth: &growthTime,
		},
		{
			file: "heap-allocations.svg", title: "Heap allocations",
			subtitle: "Labels show allocations / bytes per operation. Bar scales vary by panel. Each attachment comparison shares one scale.",
			groups:   allocated, style: barAllocations, reuse: &reuseHeap, growth: &growthHeap,
		},
	}, nil
}

// logVerifiedOpens draws Open + ID on a log scale without FlatBuffers, which trusts its
// input and appears under Trusted ID instead.
//
// Takes opened (*series) which holds the Open + ID timings.
func logVerifiedOpens(opened *series) {
	const flatBuffers = 2
	opened.logScale = true
	for column := range opened.points {
		opened.points[column][flatBuffers] = point{}
	}
}

// attachmentGrowth reads the totals for a batch of growing attachments.
//
// Takes benchmarks (string) which contains the benchmark README.
//
// Returns times (series) which compares the fresh and reused batch timings.
// Returns heap (series) which compares the batch allocation counts.
// Returns err (error) which reports missing or malformed measurements.
func attachmentGrowth(benchmarks string) (times, heap series, err error) {
	headings := benchdoc.AttachmentGrowthHeadings[:]
	rows, err := table(benchmarks, headings, 1)
	if err != nil {
		return series{}, series{}, err
	}
	times = newSeries("", len(headings)-1)
	heap = newSeries("", len(headings)-1)
	err = addAttachmentColumns(&times, &heap, 0, rows)
	return times, heap, err
}

// addAttachmentColumns fills the time and allocation columns for one operation.
//
// Takes times (*series) which receives the elapsed times.
// Takes heap (*series) which receives the allocation counts and byte labels.
// Takes start (int) which identifies the first column for this operation.
// Takes rows ([][]string) which supplies the measurements in format order.
//
// Returns error which reports an unexpected format or invalid measurement.
func addAttachmentColumns(times, heap *series, start int, rows [][]string) error {
	for row, cells := range rows {
		if cells[0] != benchdoc.Formats[row].Label {
			return fmt.Errorf("unexpected attachment format %q", cells[0])
		}
		for i, cell := range cells[1:] {
			elapsed, allocations, err := measurement(cell)
			if err != nil {
				return err
			}
			times.points[start+i][row] = elapsed
			heap.points[start+i][row] = allocations
		}
	}
	return nil
}

// trustedTimes compares the two readers that can use already verified bytes.
//
// Takes readme (string) which holds the ID comparison.
// Takes opened (*series) which includes the same FlatBuffers call.
//
// Returns series which contains only the two trusted timings.
// Returns error which reports an invalid table or inconsistent FlatBuffers time.
func trustedTimes(readme string, opened *series) (series, error) {
	const flatBuffers = 2
	rows, err := table(readme, benchdoc.TrustedHeadings[:], len(benchdoc.Workloads))
	if err != nil {
		return series{}, err
	}
	result := newSeries("Trusted ID", len(benchdoc.Workloads))
	for column, cells := range rows {
		if cells[0] != benchdoc.Workloads[column].Label || cells[2] != opened.points[column][flatBuffers].label {
			return series{}, fmt.Errorf("inconsistent trusted ID comparison for %q", cells[0])
		}
		ns, err := number(cells[1])
		if err != nil || ns == 0 {
			return series{}, fmt.Errorf("invalid trusted ID time %q", cells[1])
		}
		result.points[column][0] = point{cells[1], ns}
		result.points[column][flatBuffers] = opened.points[column][flatBuffers]
	}
	return result, nil
}

// table extracts the cells under a Markdown table header.
//
// Takes readme (string) which holds the complete document.
// Takes headings ([]string) which identifies the table and its columns.
// Takes count (int) which sets the required number of data rows.
//
// Returns [][]string which contains the rows in display order.
// Returns error which reports a missing header or unexpected table dimensions.
func table(readme string, headings []string, count int) ([][]string, error) {
	header := "| " + strings.Join(headings, " | ") + " |"
	_, rest, found := strings.Cut(readme, header+"\n")
	if !found {
		return nil, fmt.Errorf("missing table %q", header)
	}
	body, _, _ := strings.Cut(rest, "\n\n")
	lines := strings.Split(strings.TrimSpace(body), "\n")
	if len(lines) != count+1 {
		return nil, fmt.Errorf("expected %d data rows under %q", count, header)
	}
	rows := make([][]string, count)
	for i, line := range lines[1:] {
		rows[i] = strings.Split(strings.Trim(line, "| "), " | ")
		if len(rows[i]) != len(headings) {
			return nil, fmt.Errorf("wrong number of cells in %q", line)
		}
	}
	return rows, nil
}

// measurement splits the time, byte count and allocation count in one result cell.
//
// Takes cell (string) which holds three slash-separated numbers.
//
// Returns elapsed (point) which gives the elapsed nanoseconds.
// Returns allocations (point) which pairs the allocation count with the byte count.
// Returns err (error) which reports an invalid cell.
func measurement(cell string) (elapsed, allocations point, err error) {
	const metricsPerCell = 3
	values := strings.Split(cell, " / ")
	if len(values) != metricsPerCell {
		return point{}, point{}, fmt.Errorf("invalid measurement %q", cell)
	}
	ns, timeErr := number(values[0])
	_, bytesErr := number(values[1])
	count, countErr := number(values[2])
	if err := errors.Join(timeErr, bytesErr, countErr); err != nil {
		return point{}, point{}, err
	}
	if ns == 0 {
		return point{}, point{}, fmt.Errorf("zero time in %q", cell)
	}
	return point{values[0], ns}, point{values[2] + " / " + values[1] + " B", count}, nil
}

// number parses a nonnegative measurement with optional thousands separators.
//
// Takes text (string) which contains the displayed number.
//
// Returns float64 which gives the measurement.
// Returns error which reports a negative, non-finite or malformed number.
func number(text string) (float64, error) {
	value, err := strconv.ParseFloat(strings.ReplaceAll(text, ",", ""), 64)
	if err != nil || value < 0 || math.IsNaN(value) || math.IsInf(value, 0) {
		return 0, fmt.Errorf("invalid measurement %q", text)
	}
	return value, nil
}
