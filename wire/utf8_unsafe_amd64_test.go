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

//go:build !safe && !purego && !race && !asan && !msan && amd64

package wire

import (
	"bytes"
	"fmt"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestUTF8ValidateAVX512Parity(t *testing.T) {
	t.Parallel()
	if !wordAVX512BW {
		t.Skip("AVX-512BW disabled or unavailable")
	}

	compareAll := func(t *testing.T, label string, data []byte) {
		t.Helper()
		pureValid, pureASCII := validateUTF8Pure(data)
		avx2Valid, avx2ASCII := utf8ValidateAVX2(data)
		avx512Valid, avx512ASCII := utf8ValidateAVX512(data)
		require.Equal(t, pureValid, avx2Valid, "%s: AVX2 valid mismatch", label)
		require.Equal(t, pureASCII, avx2ASCII, "%s: AVX2 allASCII mismatch", label)
		require.Equal(t, pureValid, avx512Valid, "%s: AVX-512 valid mismatch", label)
		require.Equal(t, pureASCII, avx512ASCII, "%s: AVX-512 allASCII mismatch", label)
	}

	edgeLengths := []int{64, 65, 95, 96, 127, 128, 129, 191, 192, 255, 256, 4096}
	for _, length := range edgeLengths {
		ascii := bytes.Repeat([]byte("a"), length)
		compareAll(t, fmt.Sprintf("ascii_%d", length), ascii)

		utf8Mix := make([]byte, 0, length+4)
		unit := []byte("a\xc3\xa9\xe6\x97\xa5\xf0\x9f\x8e\x89")
		for len(utf8Mix) < length {
			utf8Mix = append(utf8Mix, unit...)
		}
		compareAll(t, fmt.Sprintf("utf8_prefix_%d", length), utf8Mix[:length])
	}

	hostile := [][]byte{
		{0x80},
		{0xBF},
		{0xC0, 0x80},
		{0xC1, 0xBF},
		{0xE0, 0x9F, 0xBF},
		{0xED, 0xA0, 0x80},
		{0xF0, 0x8F, 0xBF, 0xBF},
		{0xF4, 0x90, 0x80, 0x80},
		{0xF5, 0x80, 0x80, 0x80},
		{0xFF},
		{0xC3, 'a'},
		{0xE6, 0x97, 'a'},
		{0xF0, 0x9F, 0x8E, 'a'},
	}
	base := bytes.Repeat([]byte("x"), 192)
	for _, seq := range hostile {
		for offset := range 66 {
			buffer := bytes.Clone(base)
			copy(buffer[offset:], seq)
			compareAll(t, fmt.Sprintf("hostile_%x_at_%d", seq, offset), buffer)
			for _, length := range []int{64, 65, 127, 128, 129} {
				if offset+len(seq) <= length {
					compareAll(t, fmt.Sprintf("hostile_%x_at_%d_len_%d", seq, offset, length), buffer[:length])
				}
			}
		}
	}
}
