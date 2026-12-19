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

package zstd

import (
	"encoding/binary"
	"math"
)

const (
	// tileWidth sets the row and column count for a complete 8x8 byte tile.
	tileWidth = 8

	// byteShift separates adjacent bytes in a word.
	byteShift = 8

	// pairShift separates adjacent two-byte groups in a word.
	pairShift = 16

	// wordShift separates the two halves of a 64-bit word.
	wordShift = 32

	// byteMask keeps the low byte of each pair.
	byteMask = 0x00ff00ff00ff00ff

	// pairMask keeps the low two bytes of each four-byte group.
	pairMask = 0x0000ffff0000ffff

	// wordMask keeps the low four bytes of a word.
	wordMask = 0x00000000ffffffff

	// stride4 is the specialised 4-byte matrix stride.
	stride4 = 4

	// stride8 is the specialised 8-byte matrix stride.
	stride8 = 8

	// stride16 is the specialised 16-byte matrix stride.
	stride16 = 16

	// stride24 is the specialised 24-byte matrix stride.
	stride24 = 24

	// stride32 is the specialised 32-byte matrix stride.
	stride32 = 32

	// stride64 is the specialised 64-byte matrix stride.
	stride64 = 64
)

// tileStride gives the compiler a fixed stride for common record widths. A zero-length
// array selects the caller's stride at run time.
type tileStride interface {
	[0]byte | [8]byte | [16]byte | [24]byte | [32]byte | [64]byte
}

// transpose writes a row-major byte matrix in column order.
//
// The buffers must not overlap and must each hold rows times columns bytes. Non-positive
// dimensions leave output unchanged.
//
// Takes output ([]byte) which receives the transposed bytes.
// Takes input ([]byte) which holds the entire matrix in separate storage.
// Takes rows (int) which counts the input rows.
// Takes columns (int) which counts the bytes in each input row.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
//rocq:agrees reference=linux/amd64@default claim=P-ZSTD-SIMD
//rocq:requires rows <= 0 || columns <= 0 || (rows <= math.MaxInt/columns && len(output) >= rows * columns && len(input) >= rows * columns) claim=P-ZSTD-SIMD
func transpose(output, input []byte, rows, columns int) {
	if rows <= 0 || columns <= 0 || rows > math.MaxInt/columns {
		return
	}
	switch columns {
	case 2:
		splitPair(output, input, rows)
		return
	case stride4:
		splitFour(output, input, rows)
		return
	}
	switch rows {
	case 2:
		transposePair(output, input, columns)
		return
	case stride4:
		transposeFour(output, input, columns)
		return
	}
	if transposeSIMD(output, input, rows, columns) {
		return
	}
	transposeGo(output, input, rows, columns)
}

// transposeGo transposes a byte matrix in Go with fixed strides for common row widths.
//
// Takes output ([]byte) which receives the transposed bytes.
// Takes input ([]byte) which holds the entire matrix in separate storage.
// Takes rows (int) which counts the input rows.
// Takes columns (int) which counts the bytes in each input row.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeGo(output, input []byte, rows, columns int) {
	switch columns {
	case stride8:
		transposeTiles[[0]byte, [stride8]byte](output, input, rows, columns)
		return
	case stride16:
		transposeTiles[[0]byte, [stride16]byte](output, input, rows, columns)
		return
	case stride24:
		transposeTiles[[0]byte, [stride24]byte](output, input, rows, columns)
		return
	case stride32:
		transposeTiles[[0]byte, [stride32]byte](output, input, rows, columns)
		return
	case stride64:
		transposeTiles[[0]byte, [stride64]byte](output, input, rows, columns)
		return
	}
	transposeGoByRows(output, input, rows, columns)
}

// transposeGoByRows transposes a matrix with fixed output strides for common row counts.
//
// Takes output ([]byte) which receives the transposed bytes.
// Takes input ([]byte) which holds the entire matrix in separate storage.
// Takes rows (int) which counts the input rows.
// Takes columns (int) which counts the bytes in each input row.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeGoByRows(output, input []byte, rows, columns int) {
	switch rows {
	case stride8:
		transposeTiles[[stride8]byte, [0]byte](output, input, rows, columns)
	case stride16:
		transposeTiles[[stride16]byte, [0]byte](output, input, rows, columns)
	case stride24:
		transposeTiles[[stride24]byte, [0]byte](output, input, rows, columns)
	case stride32:
		transposeTiles[[stride32]byte, [0]byte](output, input, rows, columns)
	case stride64:
		transposeTiles[[stride64]byte, [0]byte](output, input, rows, columns)
	default:
		transposeTiles[[0]byte, [0]byte](output, input, rows, columns)
	}
}

// transposeTiles transposes complete and partial 8x8 tiles.
//
// Any nonzero RowStride or ColStride array length overrides the corresponding dimension
// and must match the matrix.
//
// Takes output ([]byte) which receives the transposed matrix.
// Takes input ([]byte) which supplies the original rows from separate storage.
// Takes rows (int) which counts the input rows.
// Takes columns (int) which counts the bytes in each input row.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeTiles[RowStride, ColStride tileStride](output, input []byte, rows, columns int) {
	var rowStride RowStride
	var colStride ColStride
	effectiveRows := rows
	if len(rowStride) != 0 {
		effectiveRows = len(rowStride)
	}
	effectiveCols := columns
	if len(colStride) != 0 {
		effectiveCols = len(colStride)
	}
	fullRows := effectiveRows - effectiveRows%tileWidth
	fullColumns := effectiveCols - effectiveCols%tileWidth
	for row := 0; row < fullRows; row += tileWidth {
		for column := 0; column < fullColumns; column += tileWidth {
			transposeTile[RowStride, ColStride](
				output[column*effectiveRows+row:],
				input[row*effectiveCols+column:],
				effectiveRows, effectiveCols,
			)
		}
	}
	transposeTail(output, input, effectiveRows, effectiveCols, fullRows, fullColumns)
}

// transposeTail copies partial trailing columns and rows outside the complete tiles.
//
// Takes output ([]byte) which receives the transposed tail elements.
// Takes input ([]byte) which supplies the row-major matrix bytes.
// Takes rows (int) which counts the total input rows.
// Takes columns (int) which counts the total input columns.
// Takes fullRows (int) which counts the rows already transposed in full tiles.
// Takes fullColumns (int) which counts the columns already transposed in full tiles.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeTail(output, input []byte, rows, columns, fullRows, fullColumns int) {
	if fullColumns != columns {
		for row := range fullRows {
			for column := fullColumns; column < columns; column++ {
				output[column*rows+row] = input[row*columns+column]
			}
		}
	}
	for row := fullRows; row < rows; row++ {
		for column := range columns {
			output[column*rows+row] = input[row*columns+column]
		}
	}
}

// transposeTile transposes eight rows of eight bytes using whole words.
//
// Takes output ([]byte) which starts at the first byte of the output tile.
// Takes input ([]byte) which starts at the first byte of the input tile.
// Takes rows (int) which gives the stride between output rows.
// Takes columns (int) which gives the stride between input rows.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeTile[RowStride, ColStride tileStride](output, input []byte, rows, columns int) {
	const (
		rowA = iota
		rowB
		rowC
		rowD
		rowE
		rowF
		rowG
		rowH
	)
	var rowStride RowStride
	var colStride ColStride
	effectiveRows := rows
	if len(rowStride) != 0 {
		effectiveRows = len(rowStride)
	}
	effectiveCols := columns
	if len(colStride) != 0 {
		effectiveCols = len(colStride)
	}
	if effectiveRows < tileWidth || effectiveCols < tileWidth {
		return
	}
	source := input[:rowH*effectiveCols+tileWidth]
	destination := output[:rowH*effectiveRows+tileWidth]

	a := binary.LittleEndian.Uint64(source[rowA*effectiveCols:])
	b := binary.LittleEndian.Uint64(source[rowB*effectiveCols:])
	c := binary.LittleEndian.Uint64(source[rowC*effectiveCols:])
	d := binary.LittleEndian.Uint64(source[rowD*effectiveCols:])
	e := binary.LittleEndian.Uint64(source[rowE*effectiveCols:])
	f := binary.LittleEndian.Uint64(source[rowF*effectiveCols:])
	g := binary.LittleEndian.Uint64(source[rowG*effectiveCols:])
	h := binary.LittleEndian.Uint64(source[rowH*effectiveCols:])

	a, b, c, d, e, f, g, h = transpose8x8Words(a, b, c, d, e, f, g, h)

	binary.LittleEndian.PutUint64(destination[rowA*effectiveRows:], a)
	binary.LittleEndian.PutUint64(destination[rowB*effectiveRows:], b)
	binary.LittleEndian.PutUint64(destination[rowC*effectiveRows:], c)
	binary.LittleEndian.PutUint64(destination[rowD*effectiveRows:], d)
	binary.LittleEndian.PutUint64(destination[rowE*effectiveRows:], e)
	binary.LittleEndian.PutUint64(destination[rowF*effectiveRows:], f)
	binary.LittleEndian.PutUint64(destination[rowG*effectiveRows:], g)
	binary.LittleEndian.PutUint64(destination[rowH*effectiveRows:], h)
}

// transposePair interleaves the two byte columns of a 16-bit vector.
//
// Takes output ([]byte) which receives the interleaved bytes.
// Takes input ([]byte) which holds two consecutive rows in separate storage.
// Takes columns (int) which counts the elements in each row.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposePair(output, input []byte, columns int) {
	left, right := input[:columns], input[columns:2*columns]
	destination := output[:2*columns]
	for len(left) >= tileWidth && len(right) >= tileWidth && len(destination) >= 2*tileWidth {
		a := binary.LittleEndian.Uint64(left)
		b := binary.LittleEndian.Uint64(right)
		a, b = swapGroups(a, b, byteShift, byteMask)
		a, b = swapGroups(a, b, pairShift, pairMask)
		a, b = swapGroups(a, b, wordShift, wordMask)
		binary.LittleEndian.PutUint64(destination, a)
		binary.LittleEndian.PutUint64(destination[tileWidth:], b)
		left, right, destination = left[tileWidth:], right[tileWidth:], destination[2*tileWidth:]
	}
	for index, value := range left {
		destination[2*index] = value
		destination[2*index+1] = right[index]
	}
}

// transposeFour interleaves the four byte columns of a 32-bit vector.
//
// Takes output ([]byte) which receives the interleaved bytes.
// Takes input ([]byte) which holds four consecutive rows in separate storage.
// Takes columns (int) which counts the elements in each row.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func transposeFour(output, input []byte, columns int) {
	const (
		lastRow  = 3
		rowCount = lastRow + 1
	)
	first, second := input[:columns], input[columns:2*columns]
	third, fourth := input[2*columns:lastRow*columns], input[lastRow*columns:rowCount*columns]
	destination := output[:rowCount*columns]
	for len(first) >= tileWidth && len(second) >= tileWidth &&
		len(third) >= tileWidth && len(fourth) >= tileWidth && len(destination) >= rowCount*tileWidth {
		a := binary.LittleEndian.Uint64(first)
		b := binary.LittleEndian.Uint64(second)
		c := binary.LittleEndian.Uint64(third)
		d := binary.LittleEndian.Uint64(fourth)
		a, b = swapGroups(a, b, byteShift, byteMask)
		c, d = swapGroups(c, d, byteShift, byteMask)
		a, c = swapGroups(a, c, pairShift, pairMask)
		b, d = swapGroups(b, d, pairShift, pairMask)
		a, b = swapGroups(a, b, wordShift, wordMask)
		c, d = swapGroups(c, d, wordShift, wordMask)
		binary.LittleEndian.PutUint64(destination, a)
		binary.LittleEndian.PutUint64(destination[tileWidth:], c)
		binary.LittleEndian.PutUint64(destination[2*tileWidth:], b)
		binary.LittleEndian.PutUint64(destination[lastRow*tileWidth:], d)
		first, second = first[tileWidth:], second[tileWidth:]
		third, fourth = third[tileWidth:], fourth[tileWidth:]
		destination = destination[rowCount*tileWidth:]
	}
	for index, value := range first {
		destination[rowCount*index] = value
		destination[rowCount*index+1] = second[index]
		destination[rowCount*index+2] = third[index]
		destination[rowCount*index+lastRow] = fourth[index]
	}
}

// transpose8x8Words transposes an 8x8 byte matrix stored as eight little-endian 64-bit
// row words into eight column words.
//
// Takes a (uint64) which holds row 0.
// Takes b (uint64) which holds row 1.
// Takes c (uint64) which holds row 2.
// Takes d (uint64) which holds row 3.
// Takes e (uint64) which holds row 4.
// Takes f (uint64) which holds row 5.
// Takes g (uint64) which holds row 6.
// Takes h (uint64) which holds row 7.
//
// Returns eight uint64 column words holding the transposed byte matrix.
//
//nolint:revive // 8x8 word-matrix transpose takes and returns eight 64-bit row words
//rocq:allocates 0 claim=P-ZSTD-SIMD
//rocq:nopanic claim=P-ZSTD-SIMD
//rocq:ensures result.0 == (a&255)|((b&255)<<8)|((c&255)<<16)|((d&255)<<24)|((e&255)<<32)|((f&255)<<40)|((g&255)<<48)|((h&255)<<56) claim=P-ZSTD-SIMD
//rocq:ensures result.1 == ((a>>8)&255)|(((b>>8)&255)<<8)|(((c>>8)&255)<<16)|(((d>>8)&255)<<24)|(((e>>8)&255)<<32)|(((f>>8)&255)<<40)|(((g>>8)&255)<<48)|(((h>>8)&255)<<56) claim=P-ZSTD-SIMD
//rocq:ensures result.2 == ((a>>16)&255)|(((b>>16)&255)<<8)|(((c>>16)&255)<<16)|(((d>>16)&255)<<24)|(((e>>16)&255)<<32)|(((f>>16)&255)<<40)|(((g>>16)&255)<<48)|(((h>>16)&255)<<56) claim=P-ZSTD-SIMD
//rocq:ensures result.3 == ((a>>24)&255)|(((b>>24)&255)<<8)|(((c>>24)&255)<<16)|(((d>>24)&255)<<24)|(((e>>24)&255)<<32)|(((f>>24)&255)<<40)|(((g>>24)&255)<<48)|(((h>>24)&255)<<56) claim=P-ZSTD-SIMD
//rocq:ensures result.4 == ((a>>32)&255)|(((b>>32)&255)<<8)|(((c>>32)&255)<<16)|(((d>>32)&255)<<24)|(((e>>32)&255)<<32)|(((f>>32)&255)<<40)|(((g>>32)&255)<<48)|(((h>>32)&255)<<56) claim=P-ZSTD-SIMD
//rocq:ensures result.5 == ((a>>40)&255)|(((b>>40)&255)<<8)|(((c>>40)&255)<<16)|(((d>>40)&255)<<24)|(((e>>40)&255)<<32)|(((f>>40)&255)<<40)|(((g>>40)&255)<<48)|(((h>>40)&255)<<56) claim=P-ZSTD-SIMD
//rocq:ensures result.6 == ((a>>48)&255)|(((b>>48)&255)<<8)|(((c>>48)&255)<<16)|(((d>>48)&255)<<24)|(((e>>48)&255)<<32)|(((f>>48)&255)<<40)|(((g>>48)&255)<<48)|(((h>>48)&255)<<56) claim=P-ZSTD-SIMD
//rocq:ensures result.7 == ((a>>56)&255)|(((b>>56)&255)<<8)|(((c>>56)&255)<<16)|(((d>>56)&255)<<24)|(((e>>56)&255)<<32)|(((f>>56)&255)<<40)|(((g>>56)&255)<<48)|(((h>>56)&255)<<56) claim=P-ZSTD-SIMD
//rocq:proof rocq/proofs/transpose8x8Words.v#transpose8x8Words_contract
func transpose8x8Words(a, b, c, d, e, f, g, h uint64) (uint64, uint64, uint64, uint64, uint64, uint64, uint64, uint64) {
	r0, r1 := swapGroups(a, b, byteShift, byteMask)
	r2, r3 := swapGroups(c, d, byteShift, byteMask)
	r4, r5 := swapGroups(e, f, byteShift, byteMask)
	r6, r7 := swapGroups(g, h, byteShift, byteMask)
	r0, r2 = swapGroups(r0, r2, pairShift, pairMask)
	r1, r3 = swapGroups(r1, r3, pairShift, pairMask)
	r4, r6 = swapGroups(r4, r6, pairShift, pairMask)
	r5, r7 = swapGroups(r5, r7, pairShift, pairMask)
	r0, r4 = swapGroups(r0, r4, wordShift, wordMask)
	r1, r5 = swapGroups(r1, r5, wordShift, wordMask)
	r2, r6 = swapGroups(r2, r6, wordShift, wordMask)
	r3, r7 = swapGroups(r3, r7, wordShift, wordMask)
	return r0, r1, r2, r3, r4, r5, r6, r7
}

// swapGroups exchanges matching groups of bytes between two rows.
//
// Takes a (uint64) which contains the first row.
// Takes b (uint64) which contains the second row.
// Takes shift (uint) which separates the groups in bits.
// Takes mask (uint64) which selects the low groups in the second row.
//
// Returns first (uint64) which holds the updated first row.
// Returns second (uint64) which holds the updated second row.
//
//rocq:inline claim=P-ZSTD-SIMD
//rocq:allocates 0 claim=P-ZSTD-SIMD
//rocq:nopanic claim=P-ZSTD-SIMD
//rocq:requires shift < 64 claim=P-ZSTD-SIMD
//rocq:ensures result.0 == (a ^ (((((a >> shift) ^ b) & mask) << shift) & math.MaxUint64)) claim=P-ZSTD-SIMD
//rocq:ensures result.1 == (b ^ (((a >> shift) ^ b) & mask)) claim=P-ZSTD-SIMD
//rocq:proof rocq/proofs/swapGroups.v#swapGroups_contract
func swapGroups(a, b uint64, shift uint, mask uint64) (first, second uint64) {
	swap := ((a >> shift) ^ b) & mask
	return a ^ (swap << shift), b ^ swap
}

// splitPair separates consecutive 16-bit elements into two byte columns.
//
// Takes output ([]byte) which receives the low bytes followed by the high bytes.
// Takes input ([]byte) which holds the vector in separate storage.
// Takes count (int) which counts the elements.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func splitPair(output, input []byte, count int) {
	left, right := output[:count], output[count:2*count]
	source := input[:2*count]
	for len(left) >= tileWidth && len(right) >= tileWidth && len(source) >= 2*tileWidth {
		a := binary.LittleEndian.Uint64(source)
		b := binary.LittleEndian.Uint64(source[tileWidth:])
		a, b = swapGroups(a, b, wordShift, wordMask)
		a, b = swapGroups(a, b, pairShift, pairMask)
		a, b = swapGroups(a, b, byteShift, byteMask)
		binary.LittleEndian.PutUint64(left, a)
		binary.LittleEndian.PutUint64(right, b)
		left, right, source = left[tileWidth:], right[tileWidth:], source[2*tileWidth:]
	}
	for index := range left {
		left[index], right[index] = source[2*index], source[2*index+1]
	}
}

// splitFour separates consecutive 32-bit elements into four byte columns.
//
// Takes output ([]byte) which receives the columns in wire byte order.
// Takes input ([]byte) which holds the vector in separate storage.
// Takes count (int) which counts the elements.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func splitFour(output, input []byte, count int) {
	const (
		lastRow  = 3
		rowCount = lastRow + 1
	)
	first, second := output[:count], output[count:2*count]
	third, fourth := output[2*count:lastRow*count], output[lastRow*count:rowCount*count]
	source := input[:rowCount*count]
	for len(first) >= tileWidth && len(second) >= tileWidth &&
		len(third) >= tileWidth && len(fourth) >= tileWidth && len(source) >= rowCount*tileWidth {
		a := binary.LittleEndian.Uint64(source)
		c := binary.LittleEndian.Uint64(source[tileWidth:])
		b := binary.LittleEndian.Uint64(source[2*tileWidth:])
		d := binary.LittleEndian.Uint64(source[lastRow*tileWidth:])
		a, b = swapGroups(a, b, wordShift, wordMask)
		c, d = swapGroups(c, d, wordShift, wordMask)
		a, c = swapGroups(a, c, pairShift, pairMask)
		b, d = swapGroups(b, d, pairShift, pairMask)
		a, b = swapGroups(a, b, byteShift, byteMask)
		c, d = swapGroups(c, d, byteShift, byteMask)
		binary.LittleEndian.PutUint64(first, a)
		binary.LittleEndian.PutUint64(second, b)
		binary.LittleEndian.PutUint64(third, c)
		binary.LittleEndian.PutUint64(fourth, d)
		first, second = first[tileWidth:], second[tileWidth:]
		third, fourth = third[tileWidth:], fourth[tileWidth:]
		source = source[rowCount*tileWidth:]
	}
	for index := range first {
		first[index], second[index] = source[rowCount*index], source[rowCount*index+1]
		third[index], fourth[index] = source[rowCount*index+2], source[rowCount*index+lastRow]
	}
}
