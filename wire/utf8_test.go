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
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

func referenceValidateUTF8(data []byte) (valid, allASCII bool) {
	if !utf8.Valid(data) {
		return false, false
	}
	for _, value := range data {
		if value >= utf8.RuneSelf {
			return true, false
		}
	}
	return true, true
}

func checkValidateUTF8Matches(t *testing.T, label string, data []byte) {
	t.Helper()

	wantValid, wantASCII := referenceValidateUTF8(data)

	pureValid, pureASCII := validateUTF8Pure(data)
	require.Equal(t, wantValid, pureValid, "%s pure valid mismatch (len=%d)", label, len(data))
	require.Equal(t, wantASCII, pureASCII, "%s pure allASCII mismatch (len=%d)", label, len(data))

	gotValid, gotASCII := validateUTF8(data)
	require.Equal(t, wantValid, gotValid, "%s valid mismatch (len=%d)", label, len(data))
	require.Equal(t, wantASCII, gotASCII, "%s allASCII mismatch (len=%d)", label, len(data))
}

func TestValidateUTF8LengthsAndASCII(t *testing.T) {
	t.Parallel()

	for length := range 129 {
		ascii := make([]byte, length)
		for index := range ascii {
			ascii[index] = byte(index & 0x7F)
		}
		checkValidateUTF8Matches(t, fmt.Sprintf("ascii_%d", length), ascii)

		for position := range length {
			mutated := bytes.Clone(ascii)
			mutated[position] = 0x80
			checkValidateUTF8Matches(t, fmt.Sprintf("lone_cont_%d_at_%d", length, position), mutated)

			if position+1 < length {
				validTwo := bytes.Clone(ascii)
				validTwo[position] = 0xC3
				validTwo[position+1] = 0xA9
				checkValidateUTF8Matches(t, fmt.Sprintf("valid_2b_%d_at_%d", length, position), validTwo)
			}
		}
	}
}

func TestValidateUTF8BoundaryCodepointsAndSequences(t *testing.T) {
	t.Parallel()

	sequences := []struct {
		name string
		data []byte
	}{
		{"U+0000", []byte{0x00}},
		{"U+007F", []byte{0x7F}},
		{"U+0080", []byte{0xC2, 0x80}},
		{"U+07FF", []byte{0xDF, 0xBF}},
		{"U+0800", []byte{0xE0, 0xA0, 0x80}},
		{"U+0FFF", []byte{0xE0, 0xBF, 0xBF}},
		{"U+1000", []byte{0xE1, 0x80, 0x80}},
		{"U+D7FF", []byte{0xED, 0x9F, 0xBF}},
		{"U+E000", []byte{0xEE, 0x80, 0x80}},
		{"U+FFFF", []byte{0xEF, 0xBF, 0xBF}},
		{"U+10000", []byte{0xF0, 0x90, 0x80, 0x80}},
		{"U+3FFFF", []byte{0xF0, 0xBF, 0xBF, 0xBF}},
		{"U+40000", []byte{0xF1, 0x80, 0x80, 0x80}},
		{"U+FFFFF", []byte{0xF3, 0xBF, 0xBF, 0xBF}},
		{"U+100000", []byte{0xF4, 0x80, 0x80, 0x80}},
		{"U+10FFFF", []byte{0xF4, 0x8F, 0xBF, 0xBF}},
		{"overlong_C0_80", []byte{0xC0, 0x80}},
		{"overlong_C0_AF", []byte{0xC0, 0xAF}},
		{"overlong_C1_BF", []byte{0xC1, 0xBF}},
		{"overlong_E0_80_80", []byte{0xE0, 0x80, 0x80}},
		{"overlong_E0_9F_BF", []byte{0xE0, 0x9F, 0xBF}},
		{"surrogate_D800", []byte{0xED, 0xA0, 0x80}},
		{"surrogate_DBFF", []byte{0xED, 0xAF, 0xBF}},
		{"surrogate_DC00", []byte{0xED, 0xB0, 0x80}},
		{"surrogate_DFFF", []byte{0xED, 0xBF, 0xBF}},
		{"overlong_F0_80_80_80", []byte{0xF0, 0x80, 0x80, 0x80}},
		{"overlong_F0_8F_BF_BF", []byte{0xF0, 0x8F, 0xBF, 0xBF}},
		{"too_large_110000", []byte{0xF4, 0x90, 0x80, 0x80}},
		{"too_large_F4_BF", []byte{0xF4, 0xBF, 0xBF, 0xBF}},
		{"invalid_F5", []byte{0xF5, 0x80, 0x80, 0x80}},
		{"invalid_F8", []byte{0xF8, 0x88, 0x80, 0x80}},
		{"invalid_FE", []byte{0xFE}},
		{"invalid_FF", []byte{0xFF}},
		{"trunc_2b", []byte{0xC2}},
		{"trunc_3b_1", []byte{0xE6}},
		{"trunc_3b_2", []byte{0xE6, 0x97}},
		{"trunc_4b_1", []byte{0xF0}},
		{"trunc_4b_2", []byte{0xF0, 0x9F}},
		{"trunc_4b_3", []byte{0xF0, 0x9F, 0x8E}},
		{"extra_cont_2b", []byte{0xC2, 0x80, 0x80}},
		{"extra_cont_3b", []byte{0xE6, 0x97, 0xA5, 0x80}},
		{"extra_cont_4b", []byte{0xF0, 0x9F, 0x8E, 0x89, 0x80}},
		{"lone_80", []byte{0x80}},
		{"lone_BF", []byte{0xBF}},
		{"lead2_ascii", []byte{0xC2, 'a'}},
		{"lead3_ascii", []byte{0xE6, 0x97, 'a'}},
		{"lead4_ascii", []byte{0xF0, 0x9F, 0x8E, 'a'}},
		{"lead2_lead2", []byte{0xC2, 0xC2, 0x80}},
	}

	prefixLengths := []int{
		0, 1, 13, 14, 15, 16, 17, 29, 30, 31, 32, 33, 47, 48, 61, 62, 63, 64, 65, 95, 96,
	}
	suffixLengths := []int{0, 1, 2, 3, 15, 16, 31, 32, 64}

	for _, seq := range sequences {
		for _, prefixLen := range prefixLengths {
			for _, suffixLen := range suffixLengths {
				buffer := make([]byte, 0, prefixLen+len(seq.data)+suffixLen)
				buffer = append(buffer, bytes.Repeat([]byte{'a'}, prefixLen)...)
				buffer = append(buffer, seq.data...)
				buffer = append(buffer, bytes.Repeat([]byte{'z'}, suffixLen)...)
				checkValidateUTF8Matches(
					t,
					fmt.Sprintf("%s_pre%d_suf%d", seq.name, prefixLen, suffixLen),
					buffer,
				)
			}
		}
	}
}

func TestValidateUTF8MixedChunksAndASCIIShortcut(t *testing.T) {
	t.Parallel()

	validChunk := append(bytes.Repeat([]byte("a"), 28), []byte{0xF0, 0x9F, 0x8E, 0x89}...)
	asciiChunk := bytes.Repeat([]byte("b"), 32)
	mixed := make([]byte, 0, 160)
	mixed = append(mixed, validChunk...)
	mixed = append(mixed, asciiChunk...)
	mixed = append(mixed, validChunk...)
	mixed = append(mixed, asciiChunk[:15]...)
	checkValidateUTF8Matches(t, "mixed_valid", mixed)

	for _, ending := range [][]byte{
		{0xC2},
		{0xE6},
		{0xE6, 0x97},
		{0xF0},
		{0xF0, 0x9F},
		{0xF0, 0x9F, 0x8E},
		{0xC0},
		{0xF5},
		{0xFF},
	} {
		for _, chunkSize := range []int{16, 32, 64} {
			buffer := make([]byte, 0, chunkSize+64)
			buffer = append(buffer, bytes.Repeat([]byte("x"), chunkSize-len(ending))...)
			buffer = append(buffer, ending...)
			buffer = append(buffer, bytes.Repeat([]byte("y"), 64)...)
			checkValidateUTF8Matches(t, fmt.Sprintf("incomplete_before_ascii_%d_%x", chunkSize, ending), buffer)
			checkValidateUTF8Matches(t, fmt.Sprintf("incomplete_at_eof_%d_%x", chunkSize, ending), buffer[:chunkSize])
		}
	}

	for _, chunkSize := range []int{16, 32} {
		buffer := make([]byte, 0, chunkSize*3)
		buffer = append(buffer, bytes.Repeat([]byte("a"), chunkSize-3)...)
		buffer = append(buffer, 0xE6, 0x97, 0xA5)
		buffer = append(buffer, bytes.Repeat([]byte("b"), chunkSize)...)
		buffer = append(buffer, 0x80)
		buffer = append(buffer, bytes.Repeat([]byte("c"), chunkSize-1)...)
		checkValidateUTF8Matches(t, fmt.Sprintf("cont_after_ascii_bridge_%d", chunkSize), buffer)
	}
}

func TestValidateUTF8AllTwoBytePairsAtChunkBoundaries(t *testing.T) {
	t.Parallel()

	for _, offset := range []int{0, 15, 31, 63} {
		buffer := make([]byte, offset+2+16)
		for index := range buffer {
			buffer[index] = 'a'
		}
		for first := range 256 {
			buffer[offset] = byte(first)
			for second := range 256 {
				buffer[offset+1] = byte(second)
				wantValid, wantASCII := referenceValidateUTF8(buffer)
				gotValid, gotASCII := validateUTF8(buffer)
				require.Equal(t, wantValid, gotValid, "offset %d pair [%02x %02x] valid", offset, first, second)
				require.Equal(t, wantASCII, gotASCII, "offset %d pair [%02x %02x] allASCII", offset, first, second)
			}
		}
	}
}

func TestValidateUTF8ZeroAllocations(t *testing.T) {
	ascii := bytes.Repeat([]byte("abcdefghijklmnopqrstuvwxyz012345"), 16)
	utf8Data := bytes.Repeat([]byte("pkg/mod/caf\xc3\xa9_\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e_\xf0\x9f\x8e\x89!"), 16)

	var valid, allASCII bool
	assertZeroAllocations(t, "validateUTF8_ASCII", func() {
		valid, allASCII = validateUTF8(ascii)
	})
	assert.True(t, valid)
	assert.True(t, allASCII)

	assertZeroAllocations(t, "validateUTF8_UTF8", func() {
		valid, allASCII = validateUTF8(utf8Data)
	})
	assert.True(t, valid)
	assert.False(t, allASCII)

	asciiText := string(ascii)
	utf8Text := string(utf8Data)
	assertZeroAllocations(t, "ValidUTF8", func() {
		valid = ValidUTF8(utf8Data)
	})
	assert.True(t, valid)
	assertZeroAllocations(t, "ValidUTF8String", func() {
		valid = ValidUTF8String(asciiText) && ValidUTF8String(utf8Text)
	})
	assert.True(t, valid)
	assert.False(t, ValidUTF8([]byte{0xff}))
	assert.False(t, ValidUTF8String("\xff"))
}

func FuzzValidateUTF8MatchesStdlib(f *testing.F) {
	f.Add([]byte(""))
	f.Add([]byte("hello world"))
	f.Add(bytes.Repeat([]byte("a"), 31))
	f.Add(bytes.Repeat([]byte("a"), 32))
	f.Add(bytes.Repeat([]byte("a"), 65))
	f.Add([]byte("caf\xc3\xa9_\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e_\xf0\x9f\x8e\x89"))
	f.Add(append(bytes.Repeat([]byte("a"), 30), 0xF0, 0x9F, 0x8E, 0x89))
	f.Add(append(bytes.Repeat([]byte("a"), 31), 0xED, 0xA0, 0x80))
	f.Add(append(bytes.Repeat([]byte("a"), 15), 0xE0, 0x9F, 0xBF))
	f.Add(append(bytes.Repeat([]byte("a"), 31), 0xF4, 0x90, 0x80, 0x80))

	f.Fuzz(func(t *testing.T, data []byte) {
		wantValid, wantASCII := referenceValidateUTF8(data)
		gotValid, gotASCII := validateUTF8(data)
		require.Equal(t, wantValid, gotValid)
		require.Equal(t, wantASCII, gotASCII)
		pureValid, pureASCII := validateUTF8Pure(data)
		require.Equal(t, wantValid, pureValid)
		require.Equal(t, wantASCII, pureASCII)
	})
}

func BenchmarkValidateUTF8(b *testing.B) {
	cases := []struct {
		name string
		data []byte
	}{
		{name: "ASCII_64B", data: bytes.Repeat([]byte("a"), 64)},
		{name: "ASCII_4KiB", data: bytes.Repeat([]byte("pkg/module_0001/internal/symbol_name_00001"), 98)},
		{name: "ASCII_160KiB", data: bytes.Repeat([]byte("pkg/module_0001/internal/symbol_name_00001"), 3900)},
		{name: "UTF8_64B", data: []byte("pkg/mod_0001/caf\xc3\xa9_\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e_\xf0\x9f\x8e\x89_sym_000000000000000001")},
		{name: "UTF8_4KiB", data: bytes.Repeat([]byte("pkg/mod_0001/caf\xc3\xa9_\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e_sym_00001"), 110)},
		{name: "UTF8_160KiB", data: bytes.Repeat([]byte("pkg/mod_0001/caf\xc3\xa9_\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e_sym_00001"), 4400)},
	}

	for _, testCase := range cases {
		b.Run(testCase.name, func(b *testing.B) {
			b.SetBytes(int64(len(testCase.data)))
			b.ReportAllocs()
			for b.Loop() {
				valid, _ := validateUTF8(testCase.data)
				if !valid {
					b.Fatal("expected valid UTF-8")
				}
			}
		})
	}
}

var (
	asmDataPattern = regexp.MustCompile(
		`^DATA\s+([A-Za-z0-9_]+<>)\+(\d+)\(SB\)/(\d+),\s+\$(0x[0-9a-fA-F]+|\d+)$`,
	)
	asmGloblPattern = regexp.MustCompile(
		`^GLOBL\s+([A-Za-z0-9_]+<>)\(SB\),\s+RODATA\|NOPTR,\s+\$(\d+)$`,
	)
	rocqDigestPattern = regexp.MustCompile(
		`Definition\s+([A-Za-z0-9_]+)_digest\s*:\s*string\s*:=\s*\n?\s*"(sha256:[0-9a-f]{64})"%string\.`,
	)
	rocqBytesPattern = regexp.MustCompile(
		`Definition\s+([A-Za-z0-9_]+)_bytes\s*:\s*list Z\s*:=\s*\n?\s*\[([^\]]+)\]%Z\.`,
	)
)

func parseAssemblyRodata(t *testing.T, path string) map[string][]byte {
	t.Helper()

	raw, err := os.ReadFile(path)
	require.NoError(t, err)

	type entry struct {
		offset int
		width  int
		value  uint64
	}
	entries := make(map[string][]entry)
	sizes := make(map[string]int)

	for rawLine := range strings.SplitSeq(string(raw), "\n") {
		line := strings.TrimSpace(rawLine)
		if match := asmDataPattern.FindStringSubmatch(line); match != nil {
			offset, parseErr := strconv.Atoi(match[2])
			require.NoError(t, parseErr)
			width, parseErr := strconv.Atoi(match[3])
			require.NoError(t, parseErr)
			value, parseErr := strconv.ParseUint(match[4], 0, 64)
			require.NoError(t, parseErr)
			entries[match[1]] = append(entries[match[1]], entry{
				offset: offset,
				width:  width,
				value:  value,
			})
			continue
		}
		if match := asmGloblPattern.FindStringSubmatch(line); match != nil {
			size, parseErr := strconv.Atoi(match[2])
			require.NoError(t, parseErr)
			sizes[match[1]] = size
		}
	}

	symbols := make(map[string][]byte, len(sizes))
	for name, size := range sizes {
		buffer := make([]byte, size)
		for _, item := range entries[name] {
			require.Equal(t, 8, item.width, "unexpected DATA width in %s for %s", path, name)
			require.GreaterOrEqual(t, item.offset, 0)
			require.LessOrEqual(t, item.offset+item.width, size)
			binary.LittleEndian.PutUint64(buffer[item.offset:item.offset+8], item.value)
		}
		symbols[name] = buffer
	}
	return symbols
}

func parseRocqRodata(t *testing.T, path string) (digests map[string]string, tables map[string][]byte) {
	t.Helper()

	raw, err := os.ReadFile(path)
	require.NoError(t, err)
	content := string(raw)

	digests = make(map[string]string)
	for _, match := range rocqDigestPattern.FindAllStringSubmatch(content, -1) {
		digests[match[1]] = match[2]
	}

	tables = make(map[string][]byte)
	for _, match := range rocqBytesPattern.FindAllStringSubmatch(content, -1) {
		var parsed []byte
		for field := range strings.SplitSeq(match[2], ";") {
			trimmed := strings.TrimSpace(field)
			if trimmed == "" {
				continue
			}
			value, parseErr := strconv.Atoi(trimmed)
			require.NoError(t, parseErr)
			require.GreaterOrEqual(t, value, 0)
			require.LessOrEqual(t, value, 255)
			parsed = append(parsed, byte(value))
		}
		tables[match[1]] = parsed
	}
	return digests, tables
}

func sha256Digest(data []byte) string {
	sum := sha256.Sum256(data)
	return fmt.Sprintf("sha256:%x", sum)
}

func TestUTF8RodataDigestsMatchProof(t *testing.T) {
	t.Parallel()

	amd64Symbols := parseAssemblyRodata(t, "asm_utf8_amd64.s")
	arm64Symbols := parseAssemblyRodata(t, "asm_utf8_arm64.s")
	rocqDigests, rocqTables := parseRocqRodata(t, filepath.Join("..", "rocq", "proofs", "lib", "UTF8TablesProof.v"))

	cases := []struct {
		source   map[string][]byte
		asmName  string
		rocqName string
		wantLen  int
	}{
		{amd64Symbols, "utf8Byte1High<>", "utf8Byte1High", 16},
		{amd64Symbols, "utf8Byte1Low<>", "utf8Byte1Low", 16},
		{amd64Symbols, "utf8Byte2High<>", "utf8Byte2High", 16},
		{amd64Symbols, "utf8Incomplete32<>", "utf8Incomplete32", 32},
		{arm64Symbols, "utf8TablesNEON<>", "utf8TablesNEON", 64},
	}

	for _, tc := range cases {
		asmBytes, ok := tc.source[tc.asmName]
		require.True(t, ok, "missing assembly RODATA symbol %s", tc.asmName)
		require.Len(t, asmBytes, tc.wantLen, "unexpected length for %s", tc.asmName)

		proofBytes, ok := rocqTables[tc.rocqName]
		require.True(t, ok, "missing Rocq byte table %s_bytes", tc.rocqName)
		require.Equal(t, asmBytes, proofBytes, "RODATA byte drift for %s", tc.asmName)

		proofDigest, ok := rocqDigests[tc.rocqName]
		require.True(t, ok, "missing Rocq digest %s_digest", tc.rocqName)
		require.Equal(t, sha256Digest(asmBytes), proofDigest, "RODATA SHA-256 drift for %s", tc.asmName)
	}
}

func assertUTF8Differential(t *testing.T, label string, data []byte) {
	t.Helper()

	wantValid := utf8.Valid(data)
	pureValid, pureASCII := validateUTF8Pure(data)
	gotValid, gotASCII := validateUTF8(data)
	publicValid := ValidUTF8(data)

	require.Equal(t, wantValid, pureValid, "%s: validateUTF8Pure valid mismatch (len=%d)", label, len(data))
	require.Equal(t, wantValid, gotValid, "%s: validateUTF8 valid mismatch (len=%d)", label, len(data))
	require.Equal(t, wantValid, publicValid, "%s: ValidUTF8 mismatch (len=%d)", label, len(data))
	require.Equal(t, pureASCII, gotASCII, "%s: allASCII mismatch (len=%d)", label, len(data))
}

func TestUTF8SeamValidRunesAcrossAllOffsets(t *testing.T) {
	t.Parallel()

	boundaryRunes := []struct {
		name  string
		bytes []byte
	}{
		{"2b_min_U+0080", []byte{0xC2, 0x80}},
		{"2b_max_U+07FF", []byte{0xDF, 0xBF}},
		{"3b_min_U+0800", []byte{0xE0, 0xA0, 0x80}},
		{"3b_pre_surrogate_U+D7FF", []byte{0xED, 0x9F, 0xBF}},
		{"3b_post_surrogate_U+E000", []byte{0xEE, 0x80, 0x80}},
		{"3b_max_U+FFFF", []byte{0xEF, 0xBF, 0xBF}},
		{"4b_min_U+10000", []byte{0xF0, 0x90, 0x80, 0x80}},
		{"4b_mid_U+1F600", []byte{0xF0, 0x9F, 0x98, 0x80}},
		{"4b_max_U+10FFFF", []byte{0xF4, 0x8F, 0xBF, 0xBF}},
	}

	buffer := make([]byte, 128)
	for length := range 129 {
		slice := buffer[:length]
		for i := range slice {
			slice[i] = 'a'
		}
		assertUTF8Differential(t, fmt.Sprintf("all_ascii_%d", length), slice)

		for _, sample := range boundaryRunes {
			if len(sample.bytes) > length {
				continue
			}
			for offset := 0; offset <= length-len(sample.bytes); offset++ {
				copy(slice[offset:], sample.bytes)
				assertUTF8Differential(t, fmt.Sprintf("%s_len%d_off%d", sample.name, length, offset), slice)
				for k := range len(sample.bytes) {
					slice[offset+k] = 'a'
				}
			}
		}
	}
}

func TestUTF8SeamInvalidSequencesAcrossBoundaries(t *testing.T) {
	t.Parallel()

	invalidSamples := []struct {
		name  string
		bytes []byte
	}{
		{"stray_cont_80", []byte{0x80}},
		{"stray_cont_BF", []byte{0xBF}},
		{"overlong_2b_C0_80", []byte{0xC0, 0x80}},
		{"overlong_2b_C0_AF", []byte{0xC0, 0xAF}},
		{"overlong_2b_C1_BF", []byte{0xC1, 0xBF}},
		{"overlong_3b_E0_80_80", []byte{0xE0, 0x80, 0x80}},
		{"overlong_3b_E0_9F_BF", []byte{0xE0, 0x9F, 0xBF}},
		{"surrogate_min_U+D800", []byte{0xED, 0xA0, 0x80}},
		{"surrogate_mid_U+DBFF", []byte{0xED, 0xAF, 0xBF}},
		{"surrogate_low_U+DC00", []byte{0xED, 0xB0, 0x80}},
		{"surrogate_max_U+DFFF", []byte{0xED, 0xBF, 0xBF}},
		{"overlong_4b_F0_80_80_80", []byte{0xF0, 0x80, 0x80, 0x80}},
		{"overlong_4b_F0_8F_BF_BF", []byte{0xF0, 0x8F, 0xBF, 0xBF}},
		{"above_max_F4_90_80_80", []byte{0xF4, 0x90, 0x80, 0x80}},
		{"above_max_F4_BF_BF_BF", []byte{0xF4, 0xBF, 0xBF, 0xBF}},
		{"above_max_F5_80_80_80", []byte{0xF5, 0x80, 0x80, 0x80}},
		{"above_max_FF", []byte{0xFF}},
		{"truncated_2b_lead", []byte{0xC2}},
		{"truncated_3b_1", []byte{0xE2}},
		{"truncated_3b_2", []byte{0xE2, 0x82}},
		{"truncated_4b_1", []byte{0xF0}},
		{"truncated_4b_2", []byte{0xF0, 0x9F}},
		{"truncated_4b_3", []byte{0xF0, 0x9F, 0x98}},
	}

	buffer := make([]byte, 128)
	for length := 1; length <= 128; length++ {
		slice := buffer[:length]
		for i := range slice {
			slice[i] = 'x'
		}
		for _, sample := range invalidSamples {
			if len(sample.bytes) > length {
				continue
			}
			offsets := []int{0, length - len(sample.bytes)}
			for _, seam := range []int{16, 32, 48, 64, 80, 96, 112} {
				for delta := -3; delta <= 1; delta++ {
					offset := seam + delta
					if offset >= 0 && offset+len(sample.bytes) <= length {
						offsets = append(offsets, offset)
					}
				}
			}
			for _, offset := range offsets {
				copy(slice[offset:], sample.bytes)
				assertUTF8Differential(t, fmt.Sprintf("%s_len%d_off%d", sample.name, length, offset), slice)
				for k := range len(sample.bytes) {
					slice[offset+k] = 'x'
				}
			}
		}
	}
}

func TestUTF8SeamMultiRuneCrossings(t *testing.T) {
	t.Parallel()

	patterns := [][]byte{
		{0xC3, 0xA9},
		{0xE2, 0x82, 0xAC},
		{0xF0, 0x9F, 0x98, 0x80},
		{0xC3, 0xA9, 0xE2, 0x82, 0xAC, 0xF0, 0x9F, 0x98, 0x80},
	}

	for patIdx, pat := range patterns {
		full := make([]byte, 0, 128+len(pat))
		for len(full) < 128 {
			full = append(full, pat...)
		}
		for prefix := range 33 {
			combined := make([]byte, 0, prefix+128)
			for range prefix {
				combined = append(combined, 'Z')
			}
			combined = append(combined, full...)
			for length := range 129 {
				assertUTF8Differential(
					t,
					fmt.Sprintf("packed_pat%d_pre%d_len%d", patIdx, prefix, length),
					combined[:length],
				)
			}
		}
	}
}
