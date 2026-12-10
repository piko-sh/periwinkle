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
	"encoding/binary"
	"hash/maphash"
	"math/bits"
)

const (
	// stringHashLengthMix mixes the length into hashes of non-empty strings.
	stringHashLengthMix = 0x1d8e4e27c47d124f

	// stringHashHalfWord counts the bytes in a short string's half-word load.
	stringHashHalfWord = 4

	// stringHashPair counts the bytes in one pair of words mixed by the hash.
	stringHashPair = 2 * wordSize

	// stringHashQuad limits the string length handled by four word pairs.
	stringHashQuad = 4 * stringHashPair

	// stringHashStripe counts the bytes hashed together in a long string.
	stringHashStripe = 3 * stringHashPair

	// bitsPerByte is the shift between neighbouring bytes packed into a word.
	bitsPerByte = 8
)

// stringHashKeys seeds one table's hash to make collisions harder to predict.
type stringHashKeys [4]uint64

// newStringHashKeys draws random odd keys for a string index from a hash/maphash seed.
//
// Returns stringHashKeys which seeds hashString.
func newStringHashKeys() stringHashKeys {
	seed := maphash.MakeSeed()
	var keys stringHashKeys
	for index := range keys {
		keys[index] = maphash.Comparable(seed, index) | 1
	}
	return keys
}

// hashString computes a keyed hash of text.
//
// Takes text (string) which is the string to hash.
// Takes keys (*stringHashKeys) which seeds the hash.
//
// Returns uint64 which is the hash of text.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
//rocq:terminates claim=P-PERF-STRINGTABLE
func hashString(text string, keys *stringHashKeys) uint64 {
	var first, second uint64
	seed := keys[0]
	length := len(text)
	if length == 0 {
		return seed
	}
	data := stringBytesReadOnly(text)
	switch {
	case length < stringHashHalfWord:
		first = uint64(text[0]) | uint64(text[uint(length)>>1])<<bitsPerByte | uint64(text[length-1])<<(2*bitsPerByte)
	case length < wordSize:
		first = uint64(loadHalfWord(data, text, 0))
		second = uint64(loadHalfWord(data, text, length-stringHashHalfWord))
	case length <= stringHashPair:
		first = loadWord(data, text, 0)
		second = loadWord(data, text, length-wordSize)
	case length <= 2*stringHashPair:
		head := mixHash(loadWord(data, text, 0)^keys[1], loadWord(data, text, wordSize)^seed)
		tail := mixHash(loadWord(data, text, length-stringHashPair)^keys[2], loadWord(data, text, length-wordSize)^keys[len(keys)-1])
		return mixHash(head^stringHashLengthMix^uint64(length), tail^seed)
	case length <= stringHashQuad:
		head := mixHash(loadWord(data, text, 0)^keys[1], loadWord(data, text, wordSize)^seed) ^
			mixHash(loadWord(data, text, stringHashPair)^keys[2], loadWord(data, text, stringHashPair+wordSize)^keys[len(keys)-1])
		tail := mixHash(loadWord(data, text, length-2*stringHashPair)^keys[2], loadWord(data, text, length-stringHashPair-wordSize)^seed) ^
			mixHash(loadWord(data, text, length-stringHashPair)^keys[1], loadWord(data, text, length-wordSize)^keys[len(keys)-1])
		return mixHash(head^stringHashLengthMix^uint64(length), tail^seed)
	default:
		first, second, seed = hashLongString(data, text, keys)
	}
	return mixHash(stringHashLengthMix^uint64(length), mixHash(first^keys[1], second^seed))
}

// hashLongString folds a string longer than 16 bytes into two words and a seed.
//
// Takes data ([]byte) which aliases text in default builds or is nil in safe builds.
// Takes text (string) which holds more than 16 bytes.
// Takes keys (*stringHashKeys) which seeds the hash.
//
// Returns first (uint64) which is the word 16 bytes before the end.
// Returns second (uint64) which is the last word.
// Returns seed (uint64) which carries the folded earlier bytes.
//
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func hashLongString(data []byte, text string, keys *stringHashKeys) (first, second, seed uint64) {
	seed = keys[0]
	if !SafeBuild {
		remaining := data
		if len(remaining) > stringHashStripe {
			seedOne, seedTwo := seed, seed
			//rocq:decreases len(remaining)
			for len(remaining) > stringHashStripe {
				seed = mixBytesPair(remaining, keys[1], seed)
				seedOne = mixBytesPair(remaining[stringHashPair:], keys[2], seedOne)
				seedTwo = mixBytesPair(remaining[2*stringHashPair:], keys[len(keys)-1], seedTwo)
				remaining = remaining[stringHashStripe:]
			}
			seed ^= seedOne ^ seedTwo
		}
		//rocq:decreases len(remaining)
		for len(remaining) > stringHashPair {
			seed = mixBytesPair(remaining, keys[1], seed)
			remaining = remaining[stringHashPair:]
		}
		if len(data) < stringHashPair {
			return 0, 0, seed
		}
		tail := data[len(data)-stringHashPair:]
		return binary.LittleEndian.Uint64(tail), binary.LittleEndian.Uint64(tail[wordSize:]), seed
	}
	remaining := text
	if len(remaining) > stringHashStripe {
		seedOne, seedTwo := seed, seed
		//rocq:decreases len(remaining)
		for len(remaining) > stringHashStripe {
			seed = mixPair(remaining, keys[1], seed)
			seedOne = mixPair(remaining[stringHashPair:], keys[2], seedOne)
			seedTwo = mixPair(remaining[2*stringHashPair:], keys[len(keys)-1], seedTwo)
			remaining = remaining[stringHashStripe:]
		}
		seed ^= seedOne ^ seedTwo
	}
	//rocq:decreases len(remaining)
	for len(remaining) > stringHashPair {
		seed = mixPair(remaining, keys[1], seed)
		remaining = remaining[stringHashPair:]
	}
	return loadWord(nil, text, len(text)-stringHashPair), loadWord(nil, text, len(text)-wordSize), seed
}

// mixBytesPair mixes the first two words of data with a key and a running seed.
//
// Takes data ([]byte) which holds at least 16 bytes.
// Takes key (uint64) which is mixed into the first word.
// Takes seed (uint64) which is mixed into the second word.
//
// Returns uint64 which is the new seed.
//
//rocq:inline claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func mixBytesPair(data []byte, key, seed uint64) uint64 {
	return mixHash(binary.LittleEndian.Uint64(data)^key, binary.LittleEndian.Uint64(data[wordSize:])^seed)
}

// mixPair mixes the first two words of text with a key and a running seed.
//
// Takes text (string) which holds at least 16 bytes.
// Takes key (uint64) which is mixed into the first word.
// Takes seed (uint64) which is mixed into the second word.
//
// Returns uint64 which is the new seed.
//
//rocq:inline claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func mixPair(text string, key, seed uint64) uint64 {
	return mixHash(loadWord(nil, text, 0)^key, loadWord(nil, text, wordSize)^seed)
}

// mixHash multiplies two words and folds the 128-bit product.
//
// Takes left (uint64) which is the first factor.
// Takes right (uint64) which is the second factor.
//
// Returns uint64 which is the high half of the product XOR the low half.
//
//rocq:inline callers=hashString,mixPair,mixBytesPair claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func mixHash(left, right uint64) uint64 {
	high, low := bits.Mul64(left, right)
	return high ^ low
}

// loadHalfWord reads four bytes in little-endian order.
//
// Takes data ([]byte) which aliases text in default builds.
// Takes text (string) which holds at least offset+4 bytes.
// Takes offset (int) which is the first byte to read.
//
// Returns uint32 which holds the four bytes.
//
//rocq:inline callers=hashString claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func loadHalfWord(data []byte, text string, offset int) uint32 {
	if !SafeBuild {
		return binary.LittleEndian.Uint32(data[offset:])
	}
	return binary.LittleEndian.Uint32([]byte(text[offset : offset+stringHashHalfWord]))
}

// loadWord reads eight bytes in little-endian order.
//
// Takes data ([]byte) which aliases text in default builds.
// Takes text (string) which holds at least offset+8 bytes.
// Takes offset (int) which is the first byte to read.
//
// Returns uint64 which holds the eight bytes.
//
//rocq:inline callers=hashString,mixPair claim=P-PERF-STRINGTABLE
//rocq:allocates 0 claim=P-PERF-STRINGTABLE
func loadWord(data []byte, text string, offset int) uint64 {
	if !SafeBuild {
		return binary.LittleEndian.Uint64(data[offset:])
	}
	return binary.LittleEndian.Uint64([]byte(text[offset : offset+wordSize]))
}
