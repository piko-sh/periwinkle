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

package wire

import (
	"encoding/json"
	"math"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func TestJSONLimitError(t *testing.T) {
	t.Parallel()
	for _, depth := range []uint32{0, 1, DefaultMaxDepth, MaxJSONDepth} {
		err := jsonLimitError(depth)
		require.ErrorIs(t, err, ErrLimitExceeded, "depth %d", depth)
		assert.NotErrorIs(t, err, ErrJSONDepthExceeded, "depth %d", depth)
	}
	for _, depth := range []uint32{MaxJSONDepth + 1, math.MaxUint32} {
		err := jsonLimitError(depth)
		require.ErrorIs(t, err, ErrJSONDepthExceeded, "depth %d", depth)
		assert.ErrorIs(t, err, ErrLimitExceeded, "depth %d", depth)
	}
	assert.Greater(t, MaxJSONDepth, DefaultMaxDepth)
}

func TestAppendJSONString(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name  string
		want  string
		input []byte
	}{
		{name: "empty", input: nil, want: `""`},
		{name: "plain_ascii", input: []byte("hello world"), want: `"hello world"`},
		{name: "quotes_and_backslash", input: []byte(`a"b\c`), want: `"a\"b\\c"`},
		{name: "control_chars", input: []byte("\b\f\n\r\t\x00\x1f"), want: `"\b\f\n\r\t\u0000\u001f"`},
		{name: "html_safe", input: []byte(`<script>&</script>`), want: `"\u003cscript\u003e\u0026\u003c/script\u003e"`},
		{name: "line_and_para_sep", input: []byte("a\u2028b\u2029c"), want: `"a\u2028b\u2029c"`},
		{name: "utf8_multibyte", input: []byte("caf\u00e9 \U0001f680"), want: "\"caf\u00e9 \U0001f680\""},
		{name: "invalid_utf8", input: []byte{0x61, 0xff, 0xfe, 0x62}, want: `"a\ufffd\ufffdb"`},
		{name: "del_and_high_ascii", input: []byte{0x20, 0x21, 0x7e, 0x7f}, want: "\" !~\x7f\""},
		{name: "all_controls_and_html", input: []byte("\x01\x02\x07\x0e\x1e<>\"\\&"), want: `"\u0001\u0002\u0007\u000e\u001e\u003c\u003e\"\\\u0026"`},
	}

	for code := range 256 {
		current := byte(code)
		expectedSafe := current >= 0x20 && current < 0x80 && current != '"' && current != '\\' && current != '<' && current != '>' && current != '&'
		assert.Equal(t, expectedSafe, jsonSafeASCII[current], "JSON byte table entry %#x", code)
		assert.Equal(t, expectedSafe, isSafeJSONByte(current), "isSafeJSONByte(0x%02x) mismatch", code)
	}

	for _, testCase := range cases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			got := appendJSONString(nil, testCase.input)
			assert.Equal(t, testCase.want, string(got))
			require.True(t, json.Valid(got), "output must be valid JSON: %s", string(got))

			var decoded string
			require.NoError(t, json.Unmarshal(got, &decoded))
			if utf8.Valid(testCase.input) {
				assert.Equal(t, string(testCase.input), decoded)
			}
		})
	}
}

func TestAppendJSONBase64(t *testing.T) {
	t.Parallel()

	assert.Equal(t, "null", string(appendJSONBase64(nil, nil)))
	assert.Equal(t, "null", string(appendJSONBase64(nil, []byte{})))
	assert.Equal(t, `"AQID"`, string(appendJSONBase64(nil, []byte{1, 2, 3})))

	encoded := appendJSONBase64(nil, []byte("periwinkle"))
	require.True(t, json.Valid(encoded))
	var decoded []byte
	require.NoError(t, json.Unmarshal(encoded, &decoded))
	assert.Equal(t, []byte("periwinkle"), decoded)
}

func TestAppendJSONFloats(t *testing.T) {
	t.Parallel()

	assert.Equal(t, "1.5", string(appendJSONFloat32(nil, 1.5)))
	assert.Equal(t, "0", string(appendJSONFloat32(nil, 0)))
	assert.Equal(t, `"NaN"`, string(appendJSONFloat32(nil, float32(math.NaN()))))
	assert.Equal(t, `"Infinity"`, string(appendJSONFloat32(nil, float32(math.Inf(1)))))
	assert.Equal(t, `"-Infinity"`, string(appendJSONFloat32(nil, float32(math.Inf(-1)))))

	assert.Equal(t, "3.141592653589793", string(appendJSONFloat64(nil, math.Pi)))
	assert.Equal(t, `"NaN"`, string(appendJSONFloat64(nil, math.NaN())))
	assert.Equal(t, `"Infinity"`, string(appendJSONFloat64(nil, math.Inf(1))))
	assert.Equal(t, `"-Infinity"`, string(appendJSONFloat64(nil, math.Inf(-1))))

	for _, sample := range [][]byte{
		appendJSONFloat32(nil, float32(math.NaN())),
		appendJSONFloat32(nil, float32(math.Inf(1))),
		appendJSONFloat32(nil, float32(math.Inf(-1))),
		appendJSONFloat64(nil, math.NaN()),
		appendJSONFloat64(nil, math.Inf(1)),
		appendJSONFloat64(nil, math.Inf(-1)),
	} {
		assert.True(t, json.Valid(sample), "expected valid JSON for %s", string(sample))
	}
}

func FuzzAppendJSONString(f *testing.F) {
	f.Add([]byte("plain"))
	f.Add([]byte(`<tag>&"quote"\`))
	f.Add([]byte("a\u2028b\u2029c\x00\x01\x1f"))
	f.Add([]byte{0xff, 0xfe, 0x80, 0xc0})

	f.Fuzz(func(t *testing.T, data []byte) {
		got := appendJSONString(nil, data)
		require.True(t, json.Valid(got), "invalid JSON produced: %q", string(got))
		require.True(t, equalJSONStringOutput(got, marshalJSONStringReference(string(data))))

		var decoded string
		require.NoError(t, json.Unmarshal(got, &decoded))
		if utf8.Valid(data) {
			assert.Equal(t, string(data), decoded)
		}
	})
}

func TestAppendJSONStringMatchesStandardLibrary(t *testing.T) {
	t.Parallel()

	samples := [][]byte{
		nil,
		{},
		[]byte("hello world"),
		[]byte(`<script>&"quote"\</script>`),
		[]byte("\b\f\n\r\t\x00\x1f"),
		[]byte("a\u2028b\u2029c"),
		[]byte("caf\u00e9 \U0001f680"),
		{0x61, 0xff, 0xfe, 0x62},
	}
	for _, sample := range samples {
		got := appendJSONStringForEquivalence(string(sample))
		reference := marshalJSONStringReference(string(sample))
		require.True(t, equalJSONStringOutput(got, reference), "mismatch for %x: got=%s ref=%s", sample, string(got), string(reference))
	}
}

func TestAppendJSONStringLimit(t *testing.T) {
	t.Parallel()

	for _, input := range [][]byte{
		nil,
		[]byte("abc"),
		[]byte("no\n<>&\x01\t"),
		[]byte("aé\u2028\u2029"),
		{0xc0, 0x80, 0xff, 'x'},
	} {
		destination := []byte("prefix")
		expected := appendJSONString(destination, input)
		for _, limit := range []int{-1, 0, len(expected) - 1} {
			actual, err := appendJSONStringLimit(destination, input, limit)
			require.ErrorIs(t, err, ErrLimitExceeded)
			require.Nil(t, actual)
		}
		for _, limit := range []int{len(expected), DefaultMaxJSONBytes} {
			actual, err := appendJSONStringLimit(destination, input, limit)
			require.NoError(t, err)
			require.Equal(t, expected, actual)
		}
	}
}

func TestAppendJSONStringLimitOverlappingInput(t *testing.T) {
	t.Parallel()

	storage := []byte{'a', 0, 0, 0}
	actual, err := appendJSONStringLimit(storage[:0], storage[:1], 3)
	require.ErrorIs(t, err, ErrLimitExceeded)
	require.Nil(t, actual)
}

func TestAppendJSONBase64Limit(t *testing.T) {
	t.Parallel()

	for size := range 12 {
		input := make([]byte, size)
		destination := []byte("prefix")
		expected := appendJSONBase64(destination, input)
		for _, limit := range []int{-1, 0, len(expected) - 1} {
			actual, err := appendJSONBase64Limit(destination, input, limit)
			require.ErrorIs(t, err, ErrLimitExceeded)
			require.Nil(t, actual)
		}
		actual, err := appendJSONBase64Limit(destination, input, len(expected))
		require.NoError(t, err)
		require.Equal(t, expected, actual)
	}
}
