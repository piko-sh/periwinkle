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

package compatibility

import (
	"testing"

	"github.com/stretchr/testify/assert"
)

func TestGoKeywordsAreRecognised(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name     string
		word     string
		expected bool
	}{
		{name: "func is a keyword", word: "func", expected: true},
		{name: "select is a keyword", word: "select", expected: true},
		{name: "a type name is not a keyword", word: "Widget", expected: false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.expected, isGoKeyword(testCase.word))
		})
	}
}

func TestStructFieldsCannotTakeGeneratedMethodNames(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name     string
		field    string
		expected bool
	}{
		{name: "Decode is generated", field: "Decode", expected: true},
		{name: "Reset is generated", field: "Reset", expected: true},
		{name: "a string accessor name is free on structs", field: "StringBytes", expected: false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.expected, isReservedStructMethodName(testCase.field))
		})
	}
}

func TestRecordFieldsCannotTakeGeneratedMethodNames(t *testing.T) {
	t.Parallel()

	testCases := []struct {
		name     string
		field    string
		isRoot   bool
		expected bool
	}{
		{name: "RecordIndex is always generated", field: "RecordIndex", isRoot: false, expected: true},
		{name: "Decode is always generated", field: "Decode", isRoot: false, expected: true},
		{name: "StringBytes is free on non-root records", field: "StringBytes", isRoot: false, expected: false},
		{name: "StringBytes is generated on root records", field: "StringBytes", isRoot: true, expected: true},
		{name: "CloneStringSlab is generated on root records", field: "CloneStringSlab", isRoot: true, expected: true},
		{name: "DecodeInto is generated on root records", field: "DecodeInto", isRoot: true, expected: true},
		{name: "DecodeInto is free on non-root records", field: "DecodeInto", isRoot: false, expected: false},
		{name: "an ordinary field name is free", field: "Title", isRoot: true, expected: false},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.expected, isReservedRecordMethodName(testCase.field, testCase.isRoot))
		})
	}
}
