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

package zstd

const (
	// simdTileWidth sets the row and column count for a 16x16 AVX2 byte tile.
	simdTileWidth = 16

	// simdWideTileWidth sets the 32-element dimension for AVX-512 byte tiles.
	simdWideTileWidth = 32
)

// transposeSIMD transposes a matrix of at least eight rows and columns when AVX-512BW or
// AVX2 is enabled and both buffers cover the matrix.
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
	if !useAVX2 || rows < tileWidth || columns < tileWidth {
		return false
	}
	total := uint64(rows) * uint64(columns)
	if total > uint64(len(input)) || total > uint64(len(output)) {
		return false
	}
	if useAVX512BW && rows >= simdWideTileWidth && columns >= simdTileWidth {
		transposeSIMDAVX512(output, input, rows, columns)
	} else if useAVX512BW && rows >= simdTileWidth && columns >= simdWideTileWidth {
		transposeSIMDAVX512Band16(output, input, rows, columns)
	} else {
		transposeSIMDAVX2(output, input, rows, columns)
	}
	fullRows8 := rows &^ (tileWidth - 1)
	fullCols8 := columns &^ (tileWidth - 1)
	transposeTail(output, input, rows, columns, fullRows8, fullCols8)
	return true
}

// transposeSIMDAVX2 transposes the 8-aligned body of the matrix using AVX2 kernels.
//
// Takes output ([]byte) which receives the column-major transposed bytes.
// Takes input ([]byte) which supplies the row-major matrix in separate storage.
// Takes rows (int) which counts the input rows.
// Takes columns (int) which counts the bytes in each input row.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeSIMDAVX2(output, input []byte, rows, columns int) {
	fullRows16 := rows &^ (simdTileWidth - 1)
	fullCols16 := columns &^ (simdTileWidth - 1)
	if fullRows16 > 0 && fullCols16 > 0 {
		transpose16x16AVX2(output, input, rows, columns)
	}
	remRows := rows - fullRows16
	remCols := columns - fullCols16
	if fullRows16 > 0 && remCols >= tileWidth {
		transpose16x8AVX2(output[fullCols16*rows:], input[fullCols16:], rows, columns)
	}
	if remRows >= tileWidth && fullCols16 > 0 {
		transpose8x16AVX2(output[fullRows16:], input[fullRows16*columns:], rows, columns)
	}
	if remRows >= tileWidth && remCols >= tileWidth {
		transposeTile[[0]byte, [0]byte](
			output[fullCols16*rows+fullRows16:],
			input[fullRows16*columns+fullCols16:],
			rows, columns,
		)
	}
}

// transposeSIMDAVX512 transposes the 8-aligned body of a matrix with at least 32 rows and
// 16 columns using AVX-512BW tiles for the main 32-row bands and AVX2 for strips.
//
// Takes output ([]byte) which receives the column-major transposed bytes.
// Takes input ([]byte) which supplies the row-major matrix in separate storage.
// Takes rows (int) which counts the input rows.
// Takes columns (int) which counts the bytes in each input row.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeSIMDAVX512(output, input []byte, rows, columns int) {
	fullRows32 := rows &^ (simdWideTileWidth - 1)
	fullRows16 := rows &^ (simdTileWidth - 1)
	fullCols16 := columns &^ (simdTileWidth - 1)
	remCols := columns - fullCols16

	transpose32x16AVX512(output, input, rows, columns)
	if fullRows16 > fullRows32 {
		fullCols32 := columns &^ (simdWideTileWidth - 1)
		if fullCols32 > 0 {
			transpose16x32AVX512(output[fullRows32:], input[fullRows32*columns:], rows, columns)
		}
		transposeTileStrip(output, input, rows, columns, fullRows32, fullCols32, fullCols16)
		transposeTileStrip(output, input, rows, columns, fullRows32+tileWidth, fullCols32, fullCols16)
	}
	if remCols >= tileWidth {
		transpose16x8AVX2(output[fullCols16*rows:], input[fullCols16:], rows, columns)
	}
	remRows := rows - fullRows16
	if remRows >= tileWidth {
		transpose8x16AVX2(output[fullRows16:], input[fullRows16*columns:], rows, columns)
	}
	if remRows >= tileWidth && remCols >= tileWidth {
		transposeTile[[0]byte, [0]byte](
			output[fullCols16*rows+fullRows16:],
			input[fullRows16*columns+fullCols16:],
			rows, columns,
		)
	}
}

// transposeSIMDAVX512Band16 transposes a matrix of 16 to 31 rows and 32 or more columns.
//
// It uses AVX-512BW for the main 16x32 blocks and AVX2 or 8x8 tiles for the rest.
//
// Takes output ([]byte) which receives the column-major transposed bytes.
// Takes input ([]byte) which supplies the row-major matrix in separate storage.
// Takes rows (int) which counts the input rows.
// Takes columns (int) which counts the bytes in each input row.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeSIMDAVX512Band16(output, input []byte, rows, columns int) {
	fullRows16 := rows &^ (simdTileWidth - 1)
	fullCols32 := columns &^ (simdWideTileWidth - 1)
	fullCols16 := columns &^ (simdTileWidth - 1)
	remCols := columns - fullCols16

	transpose16x32AVX512(output, input, rows, columns)
	transposeTileStrip(output, input, rows, columns, 0, fullCols32, fullCols16)
	transposeTileStrip(output, input, rows, columns, tileWidth, fullCols32, fullCols16)
	if remCols >= tileWidth {
		transpose16x8AVX2(output[fullCols16*rows:], input[fullCols16:], rows, columns)
	}
	remRows := rows - fullRows16
	if remRows >= tileWidth {
		transpose8x16AVX2(output[fullRows16:], input[fullRows16*columns:], rows, columns)
	}
	if remRows >= tileWidth && remCols >= tileWidth {
		transposeTile[[0]byte, [0]byte](
			output[fullCols16*rows+fullRows16:],
			input[fullRows16*columns+fullCols16:],
			rows, columns,
		)
	}
}

// transposeTileStrip transposes remaining 8x8 tiles along one 8-row band.
//
// Takes output ([]byte) which receives the column-major transposed bytes.
// Takes input ([]byte) which supplies the row-major matrix in separate storage.
// Takes rows (int) which counts the input rows.
// Takes columns (int) which counts the bytes in each input row.
// Takes rowStart (int) which gives the first row of the 8-row band.
// Takes colStart (int) which gives the first column to transpose.
// Takes colEnd (int) which gives the exclusive column limit (a multiple of 8).
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeTileStrip(output, input []byte, rows, columns, rowStart, colStart, colEnd int) {
	for column := colStart; column < colEnd; column += tileWidth {
		transposeTile[[0]byte, [0]byte](
			output[column*rows+rowStart:],
			input[rowStart*columns+column:],
			rows, columns,
		)
	}
}

// transpose16x16AVX2 transposes complete 16x16 tiles.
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
func transpose16x16AVX2(output, input []byte, rows, columns int)

// transpose16x8AVX2 transposes one eight-column strip in blocks of 16 rows.
//
// The buffers must cover the strip without overlapping. The kernel uses the full matrix
// dimensions for the strides and does not check slice bounds.
//
// Takes output ([]byte) which starts at the first of eight separate output rows.
// Takes input ([]byte) which starts at the first of eight adjacent input columns.
// Takes rows (int) which counts the total input rows (at least 16).
// Takes columns (int) which counts the total input columns.
//
//go:noescape
func transpose16x8AVX2(output, input []byte, rows, columns int)

// transpose8x16AVX2 transposes one eight-row strip in blocks of 16 columns.
//
// The buffers must cover the strip without overlapping. The kernel uses the full matrix
// dimensions for the strides and does not check slice bounds.
//
// Takes output ([]byte) which starts at the first of eight adjacent output columns.
// Takes input ([]byte) which starts at the first of eight separate input rows.
// Takes rows (int) which counts the total input rows.
// Takes columns (int) which counts the total input columns (at least 16).
//
//go:noescape
func transpose8x16AVX2(output, input []byte, rows, columns int)

// transpose32x16AVX512 transposes complete 32x16 tiles using AVX-512BW registers.
//
// Both buffers must cover the full matrix and must not overlap. The assembly kernel does
// not check slice bounds.
//
// Takes output ([]byte) which receives transposed tiles with stride rows.
// Takes input ([]byte) which supplies row-major tiles with stride columns.
// Takes rows (int) which counts the total input rows (at least 32).
// Takes columns (int) which counts the total input columns (at least 16).
//
//go:noescape
func transpose32x16AVX512(output, input []byte, rows, columns int)

// transpose16x32AVX512 transposes one 16-row strip in 32-column blocks using AVX-512BW
// registers.
//
// The buffers must cover the strip without overlapping. The kernel uses the full matrix
// dimensions for the strides and does not check slice bounds.
//
// Takes output ([]byte) which starts at the first of sixteen adjacent output columns.
// Takes input ([]byte) which starts at the first of sixteen separate input rows.
// Takes rows (int) which counts the total input rows (at least 16).
// Takes columns (int) which counts the total input columns (at least 32).
//
//go:noescape
func transpose16x32AVX512(output, input []byte, rows, columns int)
