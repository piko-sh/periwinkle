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
	"fmt"
	"html"
	"math"
	"strconv"

	"piko.sh/periwinkle/tests/bench/internal/benchdoc"
)

const (
	// headingClass styles operation names and column labels.
	headingClass = "heading"

	// subtitleClass styles chart captions.
	subtitleClass = "subtitle"

	// plotWidth spans the comparison columns and the gaps between them.
	plotWidth = 1080

	// panelGap separates adjacent columns.
	panelGap = 17

	// rowHeight separates the formats within one panel.
	rowHeight = 27

	// firstRow positions the first mark below the panel's top edge.
	firstRow = 18

	// baseline aligns text with the centre of each mark.
	baseline = 5

	// inset separates labels from the edge of a panel.
	inset = 11

	// left reserves space for the format and operation names.
	left = 148

	// chartWidth includes the format names and all comparison columns.
	chartWidth = left + plotWidth + 10
)

// style selects the scale and marks for the chart.
type style int

const (
	// barSize compares encoded message sizes within each workload.
	barSize style = iota

	// barAllocations compares allocation counts within each panel.
	barAllocations

	// barTime compares timings as linear per-panel bars, with log dots for flagged rows.
	barTime
)

var (
	// colours assigns one colour to each format in the comparison table.
	colours = [...]string{"#6546be", "#147487", "#a65512", "#526789"}
)

// chart describes one figure in the README.
type chart struct {
	// reuse adds the attachment comparison when the chart measures time or memory.
	reuse *series

	// growth compares totals for a batch of growing attachments.
	growth *series

	// file names the SVG file.
	file string

	// title identifies the quantity being compared.
	title string

	// subtitle explains how to read the measurements.
	subtitle string

	// groups holds the displayed operations in order.
	groups []series

	// style selects the marks and scale.
	style style
}

// totalHeight calculates the SVG canvas height for every panel and section heading.
//
// Takes top (int) which is the top margin above the first panel.
// Takes rowGap (int) which separates adjacent operation rows.
// Takes tickHeight (int) which reserves room for log-scale tick labels.
// Takes reuseTop (int) which holds the attachment reuse section header height.
// Takes growthTop (int) which holds the growing attachments header height.
//
// Returns int which gives the complete SVG height in pixels.
func (c *chart) totalHeight(top, rowGap, tickHeight, reuseTop, growthTop int) int {
	height := top
	for i := range c.groups {
		height += rowHeight*c.groups[i].rows() + rowGap
		if c.style == barTime && c.groups[i].logScale {
			height += tickHeight
		}
	}
	if c.reuse != nil {
		height += reuseTop + rowHeight*c.reuse.rows() + rowGap
	}
	if c.growth != nil {
		height += growthTop + rowHeight*c.growth.rows() + rowGap
	}
	return height - tickHeight
}

// svg draws all operations with the same column order and format colours.
//
// Returns []byte which contains the standalone SVG document.
func (c *chart) svg() []byte {
	const (
		top        = 111
		rowGap     = 48
		tickHeight = 24
		margin     = 24
		titleY     = 39
		subtitleY  = 67
		reuseTop   = 108
		growthTop  = 70
	)
	height := c.totalHeight(top, rowGap, tickHeight, reuseTop, growthTop)
	var b bytes.Buffer
	fmt.Fprintf(&b, `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" role="img" aria-labelledby="title desc">
<title id="title">%s</title>
<desc id="desc">%s</desc>
<style>
text {font: 14px "DejaVu Sans", Arial, sans-serif; fill: #25334c; font-variant-numeric: tabular-nums}
.title {font-size: 27px; font-weight: 700; fill: #141d30}
.heading {font-size: 15px; font-weight: 700; fill: #141d30}
.subtitle {font-size: 15px; fill: #43546f}
.tick {font-size: 12px; fill: #51617a; text-anchor: middle}
.value {text-anchor: end}
</style>
<rect width="100%%" height="100%%" fill="#f5f7fc"/>
`, chartWidth, height, chartWidth, height, html.EscapeString(c.title), html.EscapeString(c.subtitle))
	text(&b, "title", margin, titleY, c.title)
	text(&b, subtitleClass, margin, subtitleY, c.subtitle)
	for i, workload := range benchdoc.Workloads {
		text(&b, headingClass, left+plotWidth*i/len(benchdoc.Workloads), top-inset, workload.Label)
	}
	y := top
	for i := range c.groups {
		g := &c.groups[i]
		text(&b, headingClass, margin, y-inset, g.name)
		g.draw(&b, c.style, y, 0, c.groups...)
		y += rowHeight*g.rows() + rowGap
		if c.style == barTime && g.logScale {
			y += tickHeight
		}
	}
	if c.reuse != nil {
		c.reuse.attachmentHeadings(&b, y)
		c.reuse.draw(&b, c.style, y+reuseTop, c.reuse.maximum())
		y += reuseTop + rowHeight*c.reuse.rows() + rowGap
	}
	if c.growth != nil {
		growthHeadings(&b, y)
		c.growth.draw(&b, c.style, y+growthTop, c.growth.maximum())
	}
	b.WriteString("</svg>\n")
	return b.Bytes()
}

// maximum finds the largest measurement in the series.
//
// Returns float64 which is zero when no positive measurement exists.
func (s *series) maximum() float64 {
	var high float64
	for _, column := range s.points {
		for _, p := range column {
			high = max(high, p.value)
		}
	}
	return high
}

// rows counts the formats that report this operation.
//
// Returns int which gives the number of labels in each workload column.
func (s *series) rows() int {
	count := 0
	for _, p := range s.points[0] {
		if p.label != "" {
			count++
		}
	}
	return count
}

// attachmentHeadings groups the fresh and reused measurements by operation.
//
// Takes b (*bytes.Buffer) which receives the SVG elements.
// Takes y (int) which positions the attachment comparison below the main results.
func (s *series) attachmentHeadings(b *bytes.Buffer, y int) {
	const (
		margin     = 24
		captionX   = 335
		titleY     = 18
		operationY = 55
		ruleY      = 66
		labelY     = 96
	)
	text(b, "title", margin, y+titleY, "64 KiB attachment")
	text(b, subtitleClass, captionX, y+titleY, "Reused decoders copy a new payload each time. Only the last column changes the content type.")
	width := plotWidth / len(s.points)
	column := 0
	for _, group := range []struct {
		operation string
		columns   []string
	}{
		{"Encode", []string{"Fresh", "Reused"}},
		{"Decode from bytes", []string{"Fresh", "Reused, same type", "Reused, changed type"}},
	} {
		x := left + column*width
		text(b, headingClass, x, y+operationY, group.operation)
		fmt.Fprintf(b, "<path d=\"M%d %dh%d\" stroke=\"#bcc9de\" stroke-width=\"2\"/>\n",
			x, y+ruleY, len(group.columns)*width-panelGap)
		for _, label := range group.columns {
			text(b, headingClass, left+column*width, y+labelY, label)
			column++
		}
	}
}

// draw labels the formats and draws all columns in the comparison.
//
// Takes b (*bytes.Buffer) which receives the SVG elements.
// Takes kind (style) which selects the marks and scale.
// Takes y (int) which sets the top edge of the panels.
// Takes sharedMax (float64) which sets a common bar scale or zero for separate scales.
// Takes groups (...series) which share a wire-size scale within each workload.
func (s *series) draw(b *bytes.Buffer, kind style, y int, sharedMax float64, groups ...series) {
	line := 0
	for format, p := range s.points[0] {
		if p.label != "" {
			text(b, "value", left-inset, y+firstRow+baseline+line*rowHeight, benchdoc.Formats[format].Label)
			line++
		}
	}
	for column := range s.points {
		high := sharedMax
		if kind == barSize {
			for _, group := range groups {
				for _, p := range group.points[column] {
					high = max(high, p.value)
				}
			}
		}
		s.panel(b, kind, column, y, high)
	}
}

// panel draws one column of measurements.
//
// Takes b (*bytes.Buffer) which receives the SVG elements.
// Takes kind (style) which selects the marks and scale.
// Takes column (int) which selects the measurements.
// Takes y (int) which gives the top of the panel.
// Takes sharedMax (float64) which sets a common bar scale or zero for a local scale.
func (s *series) panel(b *bytes.Buffer, kind style, column, y int, sharedMax float64) {
	const (
		labelWidth     = 95
		byteCountWidth = 48
		axisInset      = 13
		barHalfHeight  = 7
	)
	columnWidth := plotWidth / len(s.points)
	width := columnWidth - panelGap
	x := left + column*columnWidth
	height := (s.rows()-1)*rowHeight + 2*firstRow
	fmt.Fprintf(b, "<rect x=\"%d\" y=\"%d\" width=\"%d\" height=\"%d\" rx=\"5\" fill=\"white\"/>\n",
		x, y, width, height)
	space := width - labelWidth
	if kind == barAllocations {
		space -= byteCountWidth
	}
	high := sharedMax
	for _, p := range s.points[column] {
		high = max(high, p.value)
	}
	useLog := kind == barTime && s.logScale
	var low float64
	if useLog {
		low, high = s.logScaleAxis(b, x+axisInset, y, space, height)
	}
	line := 0
	for format, p := range s.points[column] {
		if p.label == "" {
			continue
		}
		centre := y + firstRow + line*rowHeight
		if useLog {
			position := (math.Log10(p.value) - low) / (high - low)
			fmt.Fprintf(b, "<circle cx=\"%.2f\" cy=\"%d\" r=\"5\" fill=\"%s\"/>\n",
				float64(x+axisInset)+position*float64(space), centre, colours[format])
		} else if p.value > 0 {
			length := float64(space) * p.value / high
			fmt.Fprintf(b, "<rect x=\"%d\" y=\"%d\" width=\"%.2f\" height=\"%d\" rx=\"2\" fill=\"%s\"/>\n",
				x+inset, centre-barHalfHeight, length, 2*barHalfHeight, colours[format])
		}
		text(b, "value", x+width-inset, centre+baseline, p.label)
		line++
	}
}

// logScaleAxis draws powers of ten using the range across all columns.
//
// Takes b (*bytes.Buffer) which receives the axis grid and labels.
// Takes x (int) which positions the first tick.
// Takes y (int) which positions the top of the grid.
// Takes width (int) which gives the distance between the first and last tick.
// Takes height (int) which gives the height of the grid.
//
// Returns low (float64) which is the exponent at the left edge.
// Returns high (float64) which is the exponent at the right edge.
func (s *series) logScaleAxis(b *bytes.Buffer, x, y, width, height int) (low, high float64) {
	const tickOffset = 16
	high = math.Ceil(math.Log10(s.maximum()))
	low = high - 1
	for _, column := range s.points {
		for _, p := range column {
			if p.value > 0 {
				low = min(low, math.Floor(math.Log10(p.value)))
			}
		}
	}
	for exponent := low; exponent <= high; exponent++ {
		position := x + int(math.Round(float64(width)*(exponent-low)/(high-low)))
		fmt.Fprintf(b, "<path d=\"M%d %dv%d\" stroke=\"#dce3ef\"/>\n", position, y, height)
		text(b, "tick", position, y+height+tickOffset, tickLabel(int(exponent)))
	}
	return low, high
}

// growthHeadings labels the totals for a whole batch of growing attachments.
//
// Takes b (*bytes.Buffer) which receives the SVG elements.
// Takes y (int) which positions the heading below the fixed-size comparison.
func growthHeadings(b *bytes.Buffer, y int) {
	const (
		margin   = 24
		captionX = 430
		titleY   = 18
		labelY   = 58
	)
	text(b, "title", margin, y+titleY, "64 growing attachments")
	text(b, subtitleClass, captionX, y+titleY, "Batch totals. Payloads start at 64 KiB and grow by one byte. The content type stays the same.")
	labels := benchdoc.AttachmentGrowthHeadings[1:]
	for i, label := range labels {
		text(b, headingClass, left+plotWidth*i/len(labels), y+labelY, label)
	}
}

// tickLabel abbreviates powers of ten on the time axis.
//
// Takes exponent (int) which selects the power of ten in nanoseconds.
//
// Returns string which uses k for thousands and M for millions.
func tickLabel(exponent int) string {
	const (
		thousands = 3
		millions  = 6
	)
	var suffix string
	switch {
	case exponent >= millions:
		exponent -= millions
		suffix = "M"
	case exponent >= thousands:
		exponent -= thousands
		suffix = "k"
	}
	return strconv.FormatFloat(math.Pow10(exponent), 'f', -1, 64) + suffix
}

// text places a label on the chart.
//
// Takes b (*bytes.Buffer) which receives the SVG element.
// Takes class (string) which selects the text style.
// Takes x (int) which anchors the text horizontally.
// Takes y (int) which positions the baseline.
// Takes label (string) which contains plain text.
func text(b *bytes.Buffer, class string, x, y int, label string) {
	fmt.Fprintf(b, "<text class=\"%s\" x=\"%d\" y=\"%d\">%s</text>\n", class, x, y, html.EscapeString(label))
}
