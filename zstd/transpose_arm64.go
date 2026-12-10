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

//go:build !safe && !purego && !race && !asan && !msan && arm64

package zstd

const (
	// simdTileWidth sets the row and column count for a 16x16 NEON byte tile.
	simdTileWidth = 16
)

// transposeSIMD transposes a matrix of at least 16 rows and columns when NEON is enabled
// and both buffers cover the matrix.
//
// Takes output ([]byte) which receives the column-major transposed bytes.
// Takes input ([]byte) which supplies the row-major matrix in separate storage.
// Takes rows (int) which counts the input rows.
// Takes columns (int) which counts the bytes in each input row.
//
// Returns bool which reports whether the matrix was transposed.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeSIMD(output, input []byte, rows, columns int) bool {
	if !useNEON || rows < simdTileWidth || columns < simdTileWidth {
		return false
	}
	total := uint64(rows) * uint64(columns)
	if total > uint64(len(input)) || total > uint64(len(output)) {
		return false
	}
	fullRows16 := rows &^ (simdTileWidth - 1)
	fullCols16 := columns &^ (simdTileWidth - 1)
	transpose16x16NEON(output, input, rows, columns)
	remRows := rows - fullRows16
	remCols := columns - fullCols16
	if remCols >= tileWidth {
		for row := 0; row < fullRows16; row += tileWidth {
			transposeTile[[0]byte, [0]byte](
				output[fullCols16*rows+row:],
				input[row*columns+fullCols16:],
				rows, columns,
			)
		}
	}
	if remRows >= tileWidth {
		for column := 0; column < fullCols16; column += tileWidth {
			transposeTile[[0]byte, [0]byte](
				output[column*rows+fullRows16:],
				input[fullRows16*columns+column:],
				rows, columns,
			)
		}
	}
	if remRows >= tileWidth && remCols >= tileWidth {
		transposeTile[[0]byte, [0]byte](
			output[fullCols16*rows+fullRows16:],
			input[fullRows16*columns+fullCols16:],
			rows, columns,
		)
	}
	fullRows8 := rows &^ (tileWidth - 1)
	fullCols8 := columns &^ (tileWidth - 1)
	transposeTail(output, input, rows, columns, fullRows8, fullCols8)
	return true
}

// transpose16x16NEON transposes complete 16x16 tiles.
//
// Both buffers must cover the full matrix and must not overlap. The assembly kernel does
// not check slice bounds.
//
// Takes output ([]byte) which receives transposed tiles with stride rows.
// Takes input ([]byte) which supplies row-major tiles with stride columns.
// Takes rows (int) which counts the total input rows (at least 16).
// Takes columns (int) which counts the total input columns (at least 16).
//
//go:noescape
func transpose16x16NEON(output, input []byte, rows, columns int)
