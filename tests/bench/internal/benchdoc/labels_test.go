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

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestComparisonHeadings(t *testing.T) {
	withoutZstd := []string{"Workload", "Format", "Wire bytes", "Encode", "Decode", "Open + ID", "Opened ID"}
	assert.Equal(t, withoutZstd, ComparisonHeadings(false), "ComparisonHeadings(false)")
	withZstd := []string{"Workload", "Format", "Raw bytes", "Zstd bytes", "Encode", "Decode", "Open + ID", "Opened ID"}
	assert.Equal(t, withZstd, ComparisonHeadings(true), "ComparisonHeadings(true)")
}

func TestLabelsPopulated(t *testing.T) {
	checkEntries(t, "Workloads", Workloads[:])
	checkEntries(t, "Formats", Formats[:])
	checkEntries(t, "Operations", Operations[:])
	checkHeadings(t, "TrustedHeadings", TrustedHeadings[:])
	checkHeadings(t, "AttachmentEncodeHeadings", AttachmentEncodeHeadings[:])
	checkHeadings(t, "AttachmentDecodeHeadings", AttachmentDecodeHeadings[:])
	checkHeadings(t, "AttachmentGrowthHeadings", AttachmentGrowthHeadings[:])
}

func checkEntries(t *testing.T, group string, entries []Entry) {
	t.Helper()
	require.NotEmpty(t, entries, "%s is empty", group)
	names := make(map[string]bool, len(entries))
	labels := make(map[string]bool, len(entries))
	for index, entry := range entries {
		assert.NotEmpty(t, entry.Name, "%s[%d] has an empty name: %+v", group, index, entry)
		assert.NotEmpty(t, entry.Label, "%s[%d] has an empty label: %+v", group, index, entry)
		assert.False(t, names[entry.Name], "%s repeats name %q", group, entry.Name)
		assert.False(t, labels[entry.Label], "%s repeats label %q", group, entry.Label)
		names[entry.Name] = true
		labels[entry.Label] = true
	}
}

func checkHeadings(t *testing.T, group string, headings []string) {
	t.Helper()
	require.NotEmpty(t, headings, "%s is empty", group)
	seen := make(map[string]bool, len(headings))
	for index, heading := range headings {
		assert.NotEmpty(t, heading, "%s[%d] is empty", group, index)
		assert.False(t, seen[heading], "%s repeats heading %q", group, heading)
		seen[heading] = true
	}
}
