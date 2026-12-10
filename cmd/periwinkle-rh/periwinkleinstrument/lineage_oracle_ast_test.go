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

package periwinkleinstrument

import (
	"testing"

	"github.com/stretchr/testify/assert"
)

func TestParseVersionMarkerInIdentifier(t *testing.T) {
	t.Parallel()

	for _, testCase := range []struct {
		name    string
		want    uint32
		matched bool
	}{
		{name: "OrderV2", want: 2, matched: true},
		{name: "UpcastV12ToV13", want: 12, matched: true},
		{name: "V0V7", want: 7, matched: true},
		{name: "V", want: 0, matched: false},
		{name: "", want: 0, matched: false},
		{name: "Version", want: 0, matched: false},
		{name: "V99999999999", want: 0, matched: false},
	} {
		got, matched := parseVersionMarkerInIdentifier(testCase.name)
		assert.Equal(t, testCase.matched, matched, testCase.name)
		assert.Equal(t, testCase.want, got, testCase.name)
	}
}
