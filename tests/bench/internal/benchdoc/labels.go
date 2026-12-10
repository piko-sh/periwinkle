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

package benchdoc

// Entry pairs a benchmark path component with its table label.
type Entry struct {
	// Name identifies the component in the benchmark output.
	Name string

	// Label names the component in Markdown.
	Label string
}

var (
	// Workloads lists the rows in display order.
	Workloads = [...]Entry{
		{"Reading", "Sensor reading"},
		{"EventBatch", "Repeated text"},
		{"DistinctBatch", "Distinct text"},
		{"Attachment", "Attachment"},
	}

	// Formats lists the serialisers in display order.
	Formats = [...]Entry{
		{"Periwinkle", "Periwinkle"},
		{"Protobuf", "Protobuf"},
		{"FlatBuffers", "FlatBuffers"},
		{"CapnProto", "Cap'n Proto"},
	}

	// Operations lists the main timing columns in display order.
	Operations = [...]Entry{
		{"Encode", "Encode"},
		{"Decode", "Decode"},
		{"OpenAndReadID", "Open + ID"},
		{"ReadOpenedID", "Opened ID"},
	}

	// TrustedHeadings names the columns in the ID comparison.
	TrustedHeadings = [...]string{
		"Workload", "Periwinkle trusted", "FlatBuffers trusted", "Periwinkle section", "Protobuf wire scan",
	}

	// AttachmentEncodeHeadings names the columns in the attachment encoding table.
	AttachmentEncodeHeadings = [...]string{"Format", "Fresh encode", "Reused encode"}

	// AttachmentDecodeHeadings names the columns in the attachment decoding table.
	AttachmentDecodeHeadings = [...]string{"Format", "Fresh decode", "Reuse, same type", "Reuse, changed type"}

	// AttachmentGrowthHeadings names the batch totals for growing attachments.
	AttachmentGrowthHeadings = [...]string{"Format", "Fresh encode", "Reused encode", "Fresh decode", "Reused decode"}
)

// ComparisonHeadings lists the columns in the main benchmark table.
//
// Takes withZstd (bool) which includes the compressed sizes when measured.
//
// Returns []string which holds the labels in display order.
func ComparisonHeadings(withZstd bool) []string {
	headings := []string{"Workload", "Format"}
	if withZstd {
		headings = append(headings, "Raw bytes", "Zstd bytes")
	} else {
		headings = append(headings, "Wire bytes")
	}
	for _, operation := range Operations {
		headings = append(headings, operation.Label)
	}
	return headings
}
