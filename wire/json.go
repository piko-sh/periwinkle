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
	"encoding/base64"
	"math"
	"slices"
	"strconv"
	"unicode/utf8"
)

const (
	// DefaultMaxJSONBytes caps JSON inspection output at 16 MiB by default.
	DefaultMaxJSONBytes = 16 << 20

	// MaxJSONDepth limits the nodes on each tree or DAG path in JSON output.
	//
	// Generated writers enforce the cap independently of verification limits to bound stack
	// use. A deeper path fails with ErrJSONDepthExceeded.
	MaxJSONDepth uint32 = 1 << 14

	// jsonHexDigits maps each nibble to its lower-case hexadecimal digit.
	jsonHexDigits = "0123456789abcdef"

	// jsonQuoteOverhead counts the two quotation marks around a JSON string.
	jsonQuoteOverhead = 2

	// jsonUnicodeEscapeBytes counts the bytes in a single Unicode escape.
	jsonUnicodeEscapeBytes = 6

	// jsonBase64InputBlock counts the input bytes in a complete base64 block.
	jsonBase64InputBlock = 3

	// jsonBase64OutputBlock counts the output characters per padded base64 block.
	jsonBase64OutputBlock = 4

	// jsonNullBytes counts the bytes in the JSON literal null.
	jsonNullBytes = 4

	// jsonLineSeparator identifies the Unicode line separator escaped in JSON.
	jsonLineSeparator = '\u2028'

	// jsonParagraphSeparator identifies the paragraph separator escaped in JSON.
	jsonParagraphSeparator = '\u2029'

	// jsonFloat32BitSize sets single precision for floating-point formatting.
	jsonFloat32BitSize = 32

	// jsonFloat64BitSize sets double precision for floating-point formatting.
	jsonFloat64BitSize = 64

	// jsonFloatFormat selects compact decimal or exponent notation.
	jsonFloatFormat = 'g'

	// jsonFloatPrecision selects the shortest decimal that preserves the number.
	jsonFloatPrecision = -1

	// jsonHexNibbleShift moves the upper nibble into the low four bits.
	jsonHexNibbleShift = 4

	// jsonHexNibbleMask selects the lower nibble of a byte.
	jsonHexNibbleMask = 0x0f

	// jsonByteCount counts all possible input bytes.
	jsonByteCount = 1 << 8

	// jsonMinSafeASCII marks the first ASCII byte above the control range.
	jsonMinSafeASCII = 0x20
)

var (
	// jsonSafeASCII marks bytes safe to copy without escaping or UTF-8 decoding.
	jsonSafeASCII = buildSafeASCII()
)

// jsonLimitError selects the error a generated JSON writer returns when it stops at a
// limit.
//
// Takes depth (uint32) which is the nesting depth at which the writer stopped.
//
// Returns error which is ErrJSONDepthExceeded beyond MaxJSONDepth and ErrLimitExceeded
// otherwise.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-PHASE0
func jsonLimitError(depth uint32) error {
	if depth > MaxJSONDepth {
		return ErrJSONDepthExceeded
	}
	return ErrLimitExceeded
}

// appendJSONStringLimit appends an HTML-safe JSON string if the result fits in maxBytes.
//
// Invalid UTF-8 bytes become escaped replacement characters. The spare capacity of
// destination must not overlap utf8Bytes.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes utf8Bytes ([]byte) which supplies the text to escape.
// Takes maxBytes (int) which limits the result including the prefix.
//
// Returns []byte which contains the result or nil on failure.
// Returns error which is ErrLimitExceeded if the quoted string would exceed the limit.
//
//rocq:borrows utf8Bytes claim=P-WIRE-JSON
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:ensures result.1 == nil ==> len(result.0) <= maxBytes claim=P-WIRE-JSON
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-WIRE-JSON
func appendJSONStringLimit(destination, utf8Bytes []byte, maxBytes int) ([]byte, error) {
	if maxBytes < len(destination) {
		return nil, ErrLimitExceeded
	}
	remaining := maxBytes - len(destination)
	if len(utf8Bytes) >= remaining/jsonUnicodeEscapeBytes && !jsonStringFits(utf8Bytes, remaining) {
		return nil, ErrLimitExceeded
	}
	output := appendJSONString(destination, utf8Bytes)
	if len(output) > maxBytes {
		return nil, ErrLimitExceeded
	}
	return output, nil
}

// jsonStringFits reports whether a quoted string fits in the available space.
//
// Only strings near the limit need a separate scan to count escape bytes.
//
// Takes data ([]byte) which supplies the text to escape.
// Takes remaining (int) which counts the available bytes.
//
// Returns bool which reports whether the complete quoted string fits.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:terminates claim=P-WIRE-JSON
//rocq:requires remaining >= 0 claim=P-WIRE-JSON
//rocq:ensures result ==> len(data) + jsonQuoteOverhead <= remaining claim=P-WIRE-JSON
func jsonStringFits(data []byte, remaining int) bool {
	remaining -= jsonQuoteOverhead
	if len(data) > remaining {
		return false
	}
	remaining -= len(data)
	//rocq:decreases len(data) - index
	for index := 0; index < len(data); {
		current := data[index]
		switch {
		case jsonSafeASCII[current]:
			index++
		case current < utf8.RuneSelf:
			if shortJSONEscape(current) != 0 {
				remaining--
			} else {
				remaining -= jsonUnicodeEscapeBytes - 1
			}
			index++
		default:
			escape, width := escapedJSONMultibyte(data[index:])
			if escape != "" {
				remaining -= len(escape) - width
			}
			index += width
		}
		if remaining < 0 {
			return false
		}
	}
	return true
}

// appendJSONBase64Limit appends a base64 JSON string or null for empty input.
//
// The spare capacity of destination must not overlap rawBytes.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes rawBytes ([]byte) which supplies the binary data to encode.
// Takes maxBytes (int) which limits the result including the prefix.
//
// Returns []byte which contains the result or nil on failure.
// Returns error which is ErrLimitExceeded if the result would exceed the limit.
//
//rocq:borrows rawBytes claim=P-WIRE-JSON
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:ensures result.1 == nil ==> len(result.0) <= maxBytes claim=P-WIRE-JSON
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-WIRE-JSON
func appendJSONBase64Limit(destination, rawBytes []byte, maxBytes int) ([]byte, error) {
	required := uint64(jsonNullBytes)
	if len(rawBytes) != 0 {
		blocks := (uint64(len(rawBytes)) + jsonBase64InputBlock - 1) / jsonBase64InputBlock
		required = blocks*jsonBase64OutputBlock + jsonQuoteOverhead
	}
	if maxBytes < 0 || required > uint64(maxBytes) || uint64(len(destination)) > uint64(maxBytes)-required {
		return nil, ErrLimitExceeded
	}
	return appendJSONBase64(destination, rawBytes), nil
}

// appendJSONString appends an HTML-safe JSON string.
//
// Invalid UTF-8 bytes become escaped replacement characters. The spare capacity of
// destination must not overlap utf8Bytes.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes utf8Bytes ([]byte) which supplies the text to escape.
//
// Returns []byte which contains the prefix followed by the quoted string.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:borrows utf8Bytes claim=P-WIRE-JSON
//rocq:terminates claim=P-WIRE-JSON
//rocq:ensures len(result) >= len(destination) + jsonQuoteOverhead claim=P-WIRE-JSON
//rocq:ensures result[len(destination)] == '"' && result[len(result)-1] == '"' claim=P-WIRE-JSON
//rocq:ensures forall index in [0, len(destination)): result[index] == destination[index] claim=P-WIRE-JSON
//rocq:ensures forall index in [len(destination)+1, len(result)-1): result[index] >= 0x20 && result[index] != '<' && result[index] != '>' && result[index] != '&' claim=P-WIRE-JSON
func appendJSONString(destination, utf8Bytes []byte) []byte {
	output := slices.Grow(destination, len(utf8Bytes)+jsonQuoteOverhead)
	output = append(output, '"')
	start := 0
	//rocq:decreases len(utf8Bytes) - index
	for index := 0; index < len(utf8Bytes); {
		current := utf8Bytes[index]
		if jsonSafeASCII[current] {
			index++
			continue
		}
		if current < utf8.RuneSelf {
			output = append(output, utf8Bytes[start:index]...)
			output = appendEscapedJSONASCII(output, current)
			index++
			start = index
			continue
		}
		escape, width := escapedJSONMultibyte(utf8Bytes[index:])
		if escape != "" {
			output = append(output, utf8Bytes[start:index]...)
			output = append(output, escape...)
			index += width
			start = index
			continue
		}
		index += width
	}
	output = append(output, utf8Bytes[start:]...)
	return append(output, '"')
}

// appendJSONText appends text as an HTML-safe JSON string.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes text (string) which supplies the text to escape.
//
// Returns []byte which contains the prefix followed by the quoted string.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
func appendJSONText(destination []byte, text string) []byte {
	destination = append(destination, '"')
	destination = appendJSONTextContents(destination, text)
	return append(destination, '"')
}

// appendJSONTextContents appends the escaped contents of a JSON string without its
// quotation marks.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes text (string) which supplies the text to escape.
//
// Returns []byte which contains the prefix followed by the escaped text.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
func appendJSONTextContents(destination []byte, text string) []byte {
	if jsonSafeText(text) {
		return append(destination, text...)
	}
	return appendEscapedJSONTextContents(destination, text)
}

// appendEscapedJSONTextContents escapes text that holds unsafe or non-ASCII bytes.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes text (string) which supplies the text to escape.
//
// Returns []byte which contains the prefix followed by the escaped text.
//
//go:noinline
func appendEscapedJSONTextContents(destination []byte, text string) []byte {
	start := len(destination)
	destination = appendJSONString(destination, []byte(text))
	end := copy(destination[start:], destination[start+1:len(destination)-1])
	return destination[:start+end]
}

// appendJSONTextLimit appends an HTML-safe JSON string if the result fits in maxBytes.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes text (string) which supplies the text to escape.
// Takes maxBytes (int) which limits the result including the prefix.
//
// Returns []byte which contains the result or nil on failure.
// Returns error which is ErrLimitExceeded if the quoted string would exceed the limit.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:ensures result.1 == nil ==> len(result.0) <= maxBytes claim=P-WIRE-JSON
//rocq:ensures result.1 != nil ==> len(result.0) == 0 claim=P-WIRE-JSON
func appendJSONTextLimit(destination []byte, text string, maxBytes int) ([]byte, error) {
	if !jsonSafeText(text) {
		return appendJSONStringLimit(destination, []byte(text), maxBytes)
	}
	if maxBytes < len(destination) || maxBytes-len(destination) < len(text)+jsonQuoteOverhead {
		return nil, ErrLimitExceeded
	}
	return appendJSONText(destination, text), nil
}

// jsonSafeText reports whether every byte of text can appear unescaped in a JSON string.
//
// Takes text (string) which supplies the bytes to check.
//
// Returns bool which is true when no byte needs escaping or UTF-8 decoding.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-JSON
//rocq:terminates claim=P-WIRE-JSON
func jsonSafeText(text string) bool {
	for index := range len(text) {
		if !jsonSafeASCII[text[index]] {
			return false
		}
	}
	return true
}

// appendJSONBase64 appends a quoted base64 string or null for empty input.
//
// The spare capacity of destination must not overlap rawBytes.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes rawBytes ([]byte) which supplies the binary data.
//
// Returns []byte which contains the prefix followed by the JSON representation.
//
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:borrows rawBytes claim=P-WIRE-JSON
//rocq:nopanic claim=P-WIRE-JSON
//rocq:ensures len(rawBytes) == 0 ==> len(result) == len(destination) + jsonNullBytes claim=P-WIRE-JSON
//rocq:ensures len(rawBytes) > 0 ==> len(result) >= len(destination) + jsonQuoteOverhead && result[len(destination)] == '"' && result[len(result)-1] == '"' claim=P-WIRE-JSON
//rocq:ensures forall index in [0, len(destination)): result[index] == destination[index] claim=P-WIRE-JSON
func appendJSONBase64(destination, rawBytes []byte) []byte {
	if len(rawBytes) == 0 {
		return append(destination, "null"...)
	}
	destination = append(destination, '"')
	destination = base64.StdEncoding.AppendEncode(destination, rawBytes)
	return append(destination, '"')
}

// appendJSONFloat32 appends a JSON number or a quoted non-finite value.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes value (float32) which supplies the number to format.
//
// Returns []byte which contains the prefix followed by the number or quoted "NaN",
// "Infinity" or "-Infinity".
//
//rocq:nopanic claim=P-WIRE-JSON
//rocq:ensures len(result) > len(destination) claim=P-WIRE-JSON
//rocq:ensures isnan(value) ==> len(result) == len(destination) + 5 claim=P-WIRE-JSON
//rocq:ensures !isnan(value) && !isfinite(value) && !signbit(value) ==> len(result) == len(destination) + 10 claim=P-WIRE-JSON
//rocq:ensures !isnan(value) && !isfinite(value) && signbit(value) ==> len(result) == len(destination) + 11 claim=P-WIRE-JSON
//rocq:ensures forall index in [0, len(destination)): result[index] == destination[index] claim=P-WIRE-JSON
func appendJSONFloat32(destination []byte, value float32) []byte {
	widened := float64(value)
	if math.IsNaN(widened) {
		return append(destination, `"NaN"`...)
	}
	if math.IsInf(widened, 1) {
		return append(destination, `"Infinity"`...)
	}
	if math.IsInf(widened, -1) {
		return append(destination, `"-Infinity"`...)
	}
	return strconv.AppendFloat(destination, widened, jsonFloatFormat, jsonFloatPrecision, jsonFloat32BitSize)
}

// appendJSONFloat64 appends a JSON number or a quoted non-finite value.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes value (float64) which supplies the number to format.
//
// Returns []byte which contains the prefix followed by the number or quoted "NaN",
// "Infinity" or "-Infinity".
//
//rocq:nopanic claim=P-WIRE-JSON
//rocq:ensures len(result) > len(destination) claim=P-WIRE-JSON
//rocq:ensures isnan(value) ==> len(result) == len(destination) + 5 claim=P-WIRE-JSON
//rocq:ensures !isnan(value) && !isfinite(value) && !signbit(value) ==> len(result) == len(destination) + 10 claim=P-WIRE-JSON
//rocq:ensures !isnan(value) && !isfinite(value) && signbit(value) ==> len(result) == len(destination) + 11 claim=P-WIRE-JSON
//rocq:ensures forall index in [0, len(destination)): result[index] == destination[index] claim=P-WIRE-JSON
func appendJSONFloat64(destination []byte, value float64) []byte {
	if math.IsNaN(value) {
		return append(destination, `"NaN"`...)
	}
	if math.IsInf(value, 1) {
		return append(destination, `"Infinity"`...)
	}
	if math.IsInf(value, -1) {
		return append(destination, `"-Infinity"`...)
	}
	return strconv.AppendFloat(destination, value, jsonFloatFormat, jsonFloatPrecision, jsonFloat64BitSize)
}

// buildSafeASCII classifies all possible bytes for the JSON string scanner.
//
// Returns [jsonByteCount]bool which marks bytes that need no escaping or decoding.
func buildSafeASCII() (safe [jsonByteCount]bool) {
	for value := byte(jsonMinSafeASCII); value < utf8.RuneSelf; value++ {
		safe[value] = isSafeJSONByte(value)
	}
	return safe
}

// isSafeJSONByte checks whether a byte can appear unescaped in an HTML-safe JSON string.
//
// Takes current (byte) which supplies the byte to check.
//
// Returns bool which reports whether current is a safe ASCII byte.
//
//rocq:inline callers=buildSafeASCII claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-JSON
//rocq:ensures result == (current >= 0x20 && current < 0x80 && current != 0x22 && current != 0x5c && current != 0x3c && current != 0x3e && current != 0x26) claim=P-WIRE-JSON
func isSafeJSONByte(current byte) bool {
	return current >= jsonMinSafeASCII && current < utf8.RuneSelf &&
		current != '"' && current != '\\' && current != '<' && current != '>' && current != '&'
}

// escapedJSONMultibyte checks the next non-ASCII rune for escaping.
//
// Takes remaining ([]byte) which begins with the byte to decode.
//
// Returns string which contains the escape for invalid UTF-8 or a separator, otherwise an
// empty string.
// Returns int which counts the input bytes consumed by the rune or invalid byte.
//
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:borrows remaining claim=P-WIRE-JSON
//rocq:requires len(remaining) > 0 claim=P-WIRE-JSON
//rocq:nopanic claim=P-WIRE-JSON
//rocq:ensures result.1 >= 1 && result.1 <= 4 && result.1 <= len(remaining) claim=P-WIRE-JSON
//rocq:ensures len(result.0) == 0 || len(result.0) == 6 claim=P-WIRE-JSON
func escapedJSONMultibyte(remaining []byte) (string, int) {
	decoded, width := utf8.DecodeRune(remaining)
	if decoded == utf8.RuneError && width == 1 {
		return `\ufffd`, 1
	}
	if decoded == jsonLineSeparator {
		return `\u2028`, width
	}
	if decoded == jsonParagraphSeparator {
		return `\u2029`, width
	}
	return "", width
}

// appendEscapedJSONASCII appends the JSON escape for an ASCII byte.
//
// Takes destination ([]byte) which holds the prefix and may back the result.
// Takes current (byte) which requires an escape in a JSON string.
//
// Returns []byte which contains the prefix and the short or Unicode escape.
//
//rocq:inline callers=appendJSONString claim=P-PERF-INLINE
//rocq:allocates 0 except=growth claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:ensures len(result) == len(destination) + 2 || len(result) == len(destination) + 6 claim=P-WIRE-JSON
//rocq:ensures result[len(destination)] == 0x5c claim=P-WIRE-JSON
func appendEscapedJSONASCII(destination []byte, current byte) []byte {
	if second := shortJSONEscape(current); second != 0 {
		return append(destination, '\\', second)
	}
	return append(
		destination,
		'\\',
		'u',
		'0',
		'0',
		jsonHexDigits[current>>jsonHexNibbleShift],
		jsonHexDigits[current&jsonHexNibbleMask],
	)
}

// shortJSONEscape finds a two-byte JSON escape for an ASCII byte.
//
// Takes current (byte) which supplies the byte to escape.
//
// Returns byte which follows the backslash in the short escape or is zero if none exists.
//
//rocq:inline callers=appendEscapedJSONASCII claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:codegen boundschecks == 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-WIRE-JSON
//rocq:ensures current == 0x22 ==> result == 0x22 claim=P-WIRE-JSON
//rocq:ensures current == 0x5c ==> result == 0x5c claim=P-WIRE-JSON
func shortJSONEscape(current byte) byte {
	switch current {
	case '"', '\\':
		return current
	case '\b':
		return 'b'
	case '\f':
		return 'f'
	case '\n':
		return 'n'
	case '\r':
		return 'r'
	case '\t':
		return 't'
	default:
		return 0
	}
}
