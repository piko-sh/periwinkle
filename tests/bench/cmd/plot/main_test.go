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
	"encoding/xml"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/tests/bench/internal/benchdoc"
)

func TestChartsMatchPublishedResults(t *testing.T) {
	root := filepath.Join("..", "..", "..", "..")
	readme, err := os.ReadFile(filepath.Join(root, "README.md"))
	require.NoError(t, err)
	results, err := os.ReadFile(filepath.Join(root, "docs", "reference", "benchmarks.md"))
	require.NoError(t, err)
	benchmarks, err := os.ReadFile(filepath.Join(root, "tests", "bench", "README.md"))
	require.NoError(t, err)
	plots, err := charts(string(results), string(benchmarks))
	require.NoError(t, err)
	for _, plot := range plots {
		t.Run(plot.file, func(t *testing.T) {
			contents := plot.svg()
			var doc struct {
				XMLName xml.Name `xml:"svg"`
				Title   string   `xml:"title"`
				Labels  []string `xml:"text"`
			}
			require.NoError(t, xml.Unmarshal(contents, &doc))
			require.Equal(t, plot.title, doc.Title, "chart title")
			require.NotEmpty(t, doc.Labels, "missing chart labels")
			labels := []string{"Raw", "Zstandard"}
			if plot.style != barSize {
				labels = []string{
					"Fresh encode", "Fresh decode", "Reused, same type", "Reused, changed type",
					"64 growing attachments", "Reused encode", "Reused decode",
				}
			}
			for _, label := range labels {
				assert.Contains(t, doc.Labels, label, "missing label")
			}
			asset := filepath.Join("docs", "benchmarks", plot.file)
			assert.True(t, strings.Contains(string(readme), "]("+filepath.ToSlash(asset)+")"), "README does not include %s", asset)
			stored, err := os.ReadFile(filepath.Join(root, asset))
			require.NoError(t, err)
			assert.Equal(t, string(stored), string(contents), "%s is stale. Run go -C tests/bench run ./cmd/plot", asset)
		})
	}
}

func TestWireSizeScale(t *testing.T) {
	var plot chart
	plot.style = barSize
	plot.groups = []series{newSeries("Raw", 2), newSeries("Zstandard", 2)}
	plot.groups[0].points[0][0] = point{"200", 200}
	plot.groups[0].points[1][0] = point{"25", 25}
	plot.groups[1].points[0][0] = point{"100", 100}
	plot.groups[1].points[1][0] = point{"100", 100}
	var doc struct {
		Rects []struct {
			Width string `xml:"width,attr"`
			Fill  string `xml:"fill,attr"`
		} `xml:"rect"`
	}
	require.NoError(t, xml.Unmarshal(plot.svg(), &doc))
	var widths []float64
	for _, rect := range doc.Rects {
		if rect.Fill == colours[0] {
			width, err := number(rect.Width)
			require.NoError(t, err)
			widths = append(widths, width)
		}
	}
	if assert.Len(t, widths, 4, "size bar widths") {
		assert.NotZero(t, widths[0], "first size bar width")
		assert.Equal(t, []float64{widths[0], widths[0] / 4, widths[0] / 2, widths[0]}, widths,
			"expected one halved and one quadrupled size")
	}
}

func TestWallTimeLinearBarsAndLogOutlier(t *testing.T) {
	linear := newSeries("Fresh encode", 1)
	linear.points[0][0] = point{"50", 50}
	linear.points[0][1] = point{"200", 200}
	outlier := newSeries("Open + ID (log)", 1)
	outlier.logScale = true
	outlier.points[0][0] = point{"10", 10}
	outlier.points[0][1] = point{"10,000", 10000}

	plot := chart{
		file:   "wall-time.svg",
		title:  "Wall time",
		groups: []series{linear, outlier},
		style:  barTime,
	}
	var doc struct {
		Rects []struct {
			Width string `xml:"width,attr"`
			Fill  string `xml:"fill,attr"`
		} `xml:"rect"`
		Circles []struct {
			Fill string `xml:"fill,attr"`
		} `xml:"circle"`
	}
	require.NoError(t, xml.Unmarshal(plot.svg(), &doc))
	var barWidths []float64
	for _, rect := range doc.Rects {
		if rect.Fill == colours[0] || rect.Fill == colours[1] {
			width, err := number(rect.Width)
			require.NoError(t, err)
			barWidths = append(barWidths, width)
		}
	}
	if assert.Len(t, barWidths, 2, "linear bar widths") {
		assert.NotZero(t, barWidths[0], "first linear bar width")
		assert.Equal(t, 4*barWidths[0], barWidths[1], "expected 4x linear bar ratio, got widths %v", barWidths)
	}
	assert.Len(t, doc.Circles, 2, "expected 2 log-scale circles for Open + ID")
}

func TestWireSizeCells(t *testing.T) {
	var data comparison
	data.raw = newSeries("Raw", 1)
	data.zstd = newSeries("Zstandard", 1)
	for i := range data.times {
		data.times[i] = newSeries("", 1)
		data.heap[i] = newSeries("", 1)
	}
	row := []string{"Sensor reading", "Periwinkle", "104", "103", "1 / 0 / 0", "2 / 0 / 0", "3 / 0 / 0", "4 / 0 / 0"}
	require.NoError(t, data.addRow(0, row))
	require.Equal(t, 104.0, data.raw.points[0][0].value, "raw measurement does not match the table")
	require.Equal(t, 103.0, data.zstd.points[0][0].value, "compressed measurement does not match the table")
	for _, invalid := range []string{"", "0", "-1", "0.5", "NaN", "Inf"} {
		for _, column := range []int{2, 3} {
			cells := slices.Clone(row)
			cells[column] = invalid
			assert.Error(t, data.addRow(0, cells), "accepted %q in column %d", invalid, column)
		}
	}
}

func TestAttachmentGrowth(t *testing.T) {
	const input = "| Format | Fresh encode | Reused encode | Fresh decode | Reused decode |\n" +
		"| --- | ---: | ---: | ---: | ---: |\n" +
		"| Periwinkle | 9 / 128 / 64 | 3 / 2 / 1 | 7 / 256 / 128 | 4 / 6 / 3 |\n"
	times, heap, err := attachmentGrowth(input)
	require.NoError(t, err)
	for i, want := range []float64{64, 1, 128, 3} {
		assert.Equal(t, want, heap.points[i][0].value, "column %d allocations", i)
	}
	require.Equal(t, 4.0, times.points[3][0].value, "incorrect time total for reused decode")
	require.Equal(t, "3 / 6 B", heap.points[3][0].label, "incorrect heap total for reused decode")
	for _, invalid := range []string{"", strings.Replace(input, "7 / 256 / 128", "7 / 256", 1)} {
		_, _, err := attachmentGrowth(invalid)
		require.Error(t, err, "accepted incomplete attachment growth totals")
	}
}

func TestAttachmentReuse(t *testing.T) {
	var data comparison
	var tables strings.Builder
	for op, headings := range [][]string{benchdoc.AttachmentEncodeHeadings[:], benchdoc.AttachmentDecodeHeadings[:]} {
		data.times[op] = newSeries("", len(benchdoc.Workloads))
		data.heap[op] = newSeries("", len(benchdoc.Workloads))
		tables.WriteString("| " + strings.Join(headings, " | ") + " |\n")
		tables.WriteString("|" + strings.Repeat(" --- |", len(headings)) + "\n")
		for i, format := range benchdoc.Formats {
			data.times[op].points[3][i] = point{"50", 50}
			data.heap[op].points[3][i] = point{"2 / 256 B", 2}
			tables.WriteString("| " + format.Label + " | 50 / 256 / 2 | 10 / 0 / 0 |")
			if op == 1 {
				tables.WriteString(" 15 / 24 / 1 |")
			}
			tables.WriteByte('\n')
		}
		tables.WriteByte('\n')
	}
	input := tables.String()
	times, heap, err := data.attachmentReuse(input)
	require.NoError(t, err)
	for i, want := range []float64{2, 0, 2, 0, 1} {
		assert.Equal(t, want, heap.points[i][0].value, "column %d allocations", i)
	}
	require.Equal(t, "15", times.points[4][0].label, "missing time for a changing content type")
	require.Equal(t, "1 / 24 B", heap.points[4][0].label, "missing heap cost for a changing content type")
	for _, invalid := range []string{
		strings.Replace(input, "50 / 256 / 2", "60 / 256 / 2", 1),
		strings.Replace(input, "50 / 256 / 2", "50 / 128 / 1", 1),
		strings.Replace(input, "10 / 0 / 0", "invalid", 1),
		strings.Replace(input, "Periwinkle", "Protobuf", 1),
	} {
		_, _, err := data.attachmentReuse(invalid)
		require.Error(t, err, "accepted inconsistent attachment results")
	}
}

func TestTickLabel(t *testing.T) {
	for exponent, want := range map[int]string{
		-1: "0.1", 0: "1", 2: "100", 3: "1k", 5: "100k", 6: "1M", 7: "10M",
	} {
		assert.Equal(t, want, tickLabel(exponent), "tickLabel(%d)", exponent)
	}
}

func TestMeasurement(t *testing.T) {
	elapsed, heap, err := measurement("12,000 / 2,648 / 3")
	require.NoError(t, err)
	require.Equal(t, point{"12,000", 12000}, elapsed, "elapsed point")
	require.Equal(t, point{"3 / 2,648 B", 3}, heap, "heap point")
	for _, cell := range []string{"", "5 / 6", "0 / 1 / 2", "NaN / 1 / 0", "1 / -1 / 2", "1 / 2 / Inf"} {
		_, _, err := measurement(cell)
		assert.Error(t, err, "accepted invalid cell %q", cell)
	}
}

func TestTableRejectsIncompleteData(t *testing.T) {
	const header = "| Format | Size |"
	const prefix = header + "\n| --- | ---: |\n"
	for _, source := range []string{"", prefix, prefix + "| Test |", prefix + "| A | 1 |\n| B | 2 |"} {
		_, err := table(source, []string{"Format", "Size"}, 1)
		assert.Error(t, err, "accepted incomplete table %q", source)
	}
}

func TestWriteChartsReplacesStaleFiles(t *testing.T) {
	plot := chart{file: "wire-size.svg", title: "Wire size", style: barSize}
	target := filepath.Join(t.TempDir(), "charts")
	require.NoError(t, writeCharts(target, nil))
	require.NoError(t, os.WriteFile(filepath.Join(target, plot.file), []byte("stale"), 0o600))
	require.NoError(t, writeCharts(target, []chart{plot}))
	written, err := os.ReadFile(filepath.Join(target, plot.file))
	require.NoError(t, err)
	assert.Equal(t, string(plot.svg()), string(written))
}
