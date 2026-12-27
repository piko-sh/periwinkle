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

//rocq:generator wire.Value generateWriterValue inputs=all
//rocq:generator wire.ValueView generateWriterView inputs=all
package digest

import (
	"bytes"
	"cmp"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"hash"
	"io"
	"math"
	"math/rand/v2"
	"piko.sh/periwinkle/wire"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"
	"unicode/utf8"
)

type node struct {
	link     *node
	text     string
	data     []byte
	children []node
	keys     []uint64
	names    []string
	integer  int64
	unsigned uint64
	bits     uint64
	kind     byte
}

func (n node) encode(output []byte) []byte {
	output = append(output, n.kind)
	switch n.kind {
	case KindUnit, KindFalse, KindTrue:
	case KindUint:
		output = binary.AppendUvarint(output, n.unsigned)
	case KindNint:
		output = binary.AppendUvarint(output, uint64(-(n.integer + 1)))
	case KindFloat, KindRaw64:
		output = binary.BigEndian.AppendUint64(output, n.bits)
	case KindRaw32:
		output = binary.BigEndian.AppendUint32(output, uint32(n.bits))
	case KindString:
		output = binary.AppendUvarint(output, uint64(len(n.text)))
		output = append(output, n.text...)
	case KindBytes:
		output = binary.AppendUvarint(output, uint64(len(n.data)))
		output = append(output, n.data...)
	case KindList:
		output = binary.AppendUvarint(output, uint64(len(n.children)))
		for _, child := range n.children {
			output = child.encode(output)
		}
	case KindMap:
		output = binary.AppendUvarint(output, uint64(len(n.children)))
		for index, child := range n.children {
			output = binary.AppendUvarint(output, uint64(len(n.names[index])))
			output = append(output, n.names[index]...)
			output = child.encode(output)
		}
	case KindRecord:
		output = binary.AppendUvarint(output, uint64(len(n.children)))
		for index, child := range n.children {
			output = binary.AppendUvarint(output, n.keys[index])
			output = child.encode(output)
		}
	case KindTagged:
		output = binary.AppendUvarint(output, n.unsigned)
		output = n.children[0].encode(output)
	case KindLink:
		sum := sha256.Sum256(n.link.encode([]byte("PWKD\x01L")))
		output = append(output, sum[:]...)
	}
	return output
}

func referenceDigest(domain []byte, tree node) Digest {
	input := append([]byte("PWKD\x01R"), binary.AppendUvarint(nil, uint64(len(domain)))...)
	input = append(input, domain...)
	return sha256.Sum256(tree.encode(input))
}

func (n node) write(digester *Digester) {
	switch n.kind {
	case KindUnit:
		digester.Unit()
	case KindFalse:
		digester.Bool(false)
	case KindTrue:
		digester.Bool(true)
	case KindUint:
		digester.Uint(n.unsigned)
	case KindNint:
		digester.Int(n.integer)
	case KindFloat:
		digester.Float64(math.Float64frombits(n.bits))
	case KindRaw64:
		digester.RawFloat64(math.Float64frombits(n.bits))
	case KindRaw32:
		digester.RawFloat32(math.Float32frombits(uint32(n.bits)))
	case KindString:
		digester.String(n.text)
	case KindBytes:
		digester.Bytes(n.data)
	case KindList:
		digester.List(len(n.children))
		for _, child := range n.children {
			child.write(digester)
		}
	case KindMap:
		digester.Map(len(n.children))
		for index, child := range n.children {
			digester.MapKey(n.names[index])
			child.write(digester)
		}
	case KindRecord:
		digester.Record(len(n.children))
		for index, child := range n.children {
			digester.Field(n.keys[index])
			child.write(digester)
		}
	case KindTagged:
		digester.Tagged(n.unsigned)
		n.children[0].write(digester)
	case KindLink:
		digester.BeginLink(PointerKey(n.link))
		n.link.write(digester)
		digester.EndLink()
	}
}

func randomNode(random *rand.Rand, depth int) node {
	kinds := []byte{KindUnit, KindFalse, KindTrue, KindUint, KindNint, KindFloat, KindRaw32, KindRaw64, KindString, KindBytes}
	if depth < 4 {
		kinds = append(kinds, KindList, KindMap, KindRecord, KindTagged, KindLink)
	}
	kind := kinds[random.IntN(len(kinds))]
	result := node{kind: kind}
	switch kind {
	case KindUint:
		result.unsigned = random.Uint64() >> random.IntN(64)
	case KindNint:
		result.integer = -1 - int64(random.Uint64()>>(1+random.IntN(63)))
	case KindFloat:
		result.bits = wire.CanonicalF64Bits(math.Float64frombits(random.Uint64()))
	case KindRaw64:
		result.bits = random.Uint64()
	case KindRaw32:
		result.bits = uint64(random.Uint32())
	case KindString:
		result.text = strings.Repeat("é", random.IntN(3)) + strings.Repeat("x", random.IntN(700))
	case KindBytes:
		result.data = make([]byte, random.IntN(1200))
		for index := range result.data {
			result.data[index] = byte(random.Uint32())
		}
	case KindList, KindMap, KindRecord:
		count := random.IntN(5)
		for index := range count {
			result.children = append(result.children, randomNode(random, depth+1))
			result.keys = append(result.keys, uint64(index)*uint64(random.IntN(300)+1))
			result.names = append(result.names, strings.Repeat("k", index+1))
		}
	case KindTagged:
		result.unsigned = uint64(random.IntN(256))
		result.children = []node{randomNode(random, depth+1)}
	case KindLink:
		child := randomNode(random, depth+1)
		result.link = &child
	}
	return result
}

func TestDigesterMatchesReferenceEncoder(t *testing.T) {
	t.Parallel()
	random := rand.New(rand.NewPCG(1, 2))
	digester := NewDigester()
	for iteration := range 3000 {
		tree := randomNode(random, 0)
		domain := []byte(strings.Repeat("d", iteration%3))
		digester.Begin(domain)
		tree.write(digester)
		sum, err := digester.Sum()
		require.NoError(t, err)
		require.Equal(t, referenceDigest(domain, tree), sum, "iteration %d", iteration)
	}
}

func FuzzDigesterMatchesReferenceEncoder(f *testing.F) {
	f.Add(uint64(1), uint64(2))
	f.Add(uint64(0), uint64(0))
	f.Add(uint64(math.MaxUint64), uint64(7))
	digester := NewDigester()
	f.Fuzz(func(t *testing.T, seed1, seed2 uint64) {
		tree := randomNode(rand.New(rand.NewPCG(seed1, seed2)), 0)
		digester.Begin(nil)
		tree.write(digester)
		sum, err := digester.Sum()
		require.NoError(t, err)
		require.Equal(t, referenceDigest(nil, tree), sum)
	})
}

func FuzzDigesterStringsAndBytes(f *testing.F) {
	f.Add([]byte("hello"), []byte{0xff, 0xfe}, uint16(3))
	f.Add(bytes.Repeat([]byte{'a'}, 2000), []byte{}, uint16(511))
	digester := NewDigester()
	f.Fuzz(func(t *testing.T, text, data []byte, prefix uint16) {
		pad := strings.Repeat("p", int(prefix%1024))
		digester.Begin(nil)
		digester.List(3)
		digester.String(pad)
		digester.Bytes(data)
		digester.StringBytes(text)
		sum, err := digester.Sum()
		expected := node{kind: KindList, children: []node{{kind: KindString, text: pad}, {kind: KindBytes, data: data}, {kind: KindString, text: string(text)}}}
		if !isValidUTF8(text) {
			require.ErrorIs(t, err, ErrInvalidUTF8)
			require.ErrorIs(t, err, wire.ErrInvalidUTF8)
			return
		}
		require.NoError(t, err)
		require.Equal(t, referenceDigest(nil, expected), sum)

		digester.Begin(nil)
		digester.StringBytes(text)
		fromBytes, bytesErr := digester.Sum()
		require.NoError(t, bytesErr)
		digester.Begin(nil)
		digester.String(string(text))
		fromString, stringErr := digester.Sum()
		require.NoError(t, stringErr)
		require.Equal(t, fromString, fromBytes)
	})
}

func isValidUTF8(text []byte) bool {
	return strings.ToValidUTF8(string(text), "�") == string(text)
}

func TestEncodingIsPrefixFree(t *testing.T) {
	t.Parallel()
	leaves := []node{
		{kind: KindUnit}, {kind: KindFalse}, {kind: KindTrue},
		{kind: KindUint, unsigned: 0}, {kind: KindUint, unsigned: 1}, {kind: KindUint, unsigned: 127}, {kind: KindUint, unsigned: 128},
		{kind: KindNint, integer: -1}, {kind: KindNint, integer: -129},
		{kind: KindFloat, bits: 0}, {kind: KindRaw32, bits: 0}, {kind: KindRaw64, bits: 1 << 63},
		{kind: KindString, text: ""}, {kind: KindString, text: "a"}, {kind: KindBytes, data: nil}, {kind: KindBytes, data: []byte{1}},
	}
	trees := append([]node{}, leaves...)
	for _, left := range leaves {
		trees = append(trees,
			node{kind: KindList, children: []node{left}},
			node{kind: KindTagged, unsigned: 1, children: []node{left}},
			node{kind: KindRecord, keys: []uint64{0}, children: []node{left}},
			node{kind: KindMap, names: []string{"k"}, children: []node{left}},
			node{kind: KindLink, link: &left},
		)
		for _, right := range leaves {
			trees = append(trees,
				node{kind: KindList, children: []node{left, right}},
				node{kind: KindRecord, keys: []uint64{0, 1}, children: []node{left, right}},
			)
		}
	}
	trees = append(trees, node{kind: KindList}, node{kind: KindRecord}, node{kind: KindMap})
	encodings := make([][]byte, len(trees))
	for index, tree := range trees {
		encodings[index] = tree.encode(nil)
	}
	for left := range encodings {
		for right := range encodings {
			if left == right {
				continue
			}
			require.False(t, bytes.HasPrefix(encodings[right], encodings[left]),
				"encoding %x of tree %d is a prefix of %x of tree %d", encodings[left], left, encodings[right], right)
		}
	}
}

func TestDigesterMatchesPublishedWorkedVector(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	digester.Begin(nil)
	digester.Record(5)
	digester.Field(0)
	digester.String("A1")
	digester.Field(2)
	digester.Record(2)
	digester.Field(0)
	digester.Int(-5)
	digester.Field(1)
	digester.Uint(1)
	digester.Field(3)
	digester.Tagged(1)
	digester.Unit()
	digester.Field(5)
	digester.Map(2)
	digester.MapKey("a")
	digester.String("1")
	digester.MapKey("b")
	digester.String("2")
	digester.Field(8)
	digester.String("")
	sum, err := digester.Sum()
	require.NoError(t, err)
	input, err := hex.DecodeString("50574b44015200" + "0f05" + "0009024131" + "020f02000504010401" +
		"03100101" + "050c0201610901310162090132" + "080900")
	require.NoError(t, err)
	require.Equal(t, sha256.Sum256(input), sum)
	require.Equal(t, "f9ed24fce18238fb48468a62405f6991adad926f3ce6ce6e36aac5cbc8125a32", hex.EncodeToString(sum[:]))
}

func TestDigesterCanonicalisesFloatsButKeepsRawBits(t *testing.T) {
	t.Parallel()
	negativeZero := math.Copysign(0, -1)
	testCases := []struct {
		left  func(*Digester)
		right func(*Digester)
		name  string
		equal bool
	}{
		{
			name:  "negative zero equals zero",
			left:  func(digester *Digester) { digester.Float64(0) },
			right: func(digester *Digester) { digester.Float64(negativeZero) },
			equal: true,
		},
		{
			name:  "every NaN payload is one NaN",
			left:  func(digester *Digester) { digester.Float64(math.NaN()) },
			right: func(digester *Digester) { digester.Float64(math.Float64frombits(0xfff0000000000001)) },
			equal: true,
		},
		{
			name:  "float32 NaN equals float64 NaN",
			left:  func(digester *Digester) { digester.Float64(math.NaN()) },
			right: func(digester *Digester) { digester.Float32(float32(math.NaN())) },
			equal: true,
		},
		{
			name:  "float32 widens to the same float64",
			left:  func(digester *Digester) { digester.Float64(1.5) },
			right: func(digester *Digester) { digester.Float32(1.5) },
			equal: true,
		},
		{
			name:  "float32 negative zero equals zero",
			left:  func(digester *Digester) { digester.Float64(0) },
			right: func(digester *Digester) { digester.Float32(float32(negativeZero)) },
			equal: true,
		},
		{
			name:  "raw float64 keeps the sign of zero",
			left:  func(digester *Digester) { digester.RawFloat64(0) },
			right: func(digester *Digester) { digester.RawFloat64(negativeZero) },
		},
		{
			name:  "raw float32 differs from raw float64",
			left:  func(digester *Digester) { digester.RawFloat32(0) },
			right: func(digester *Digester) { digester.RawFloat64(0) },
		},
		{
			name:  "canonical float differs from raw float",
			left:  func(digester *Digester) { digester.Float64(0) },
			right: func(digester *Digester) { digester.RawFloat64(0) },
		},
		{
			name:  "non-negative int equals uint",
			left:  func(digester *Digester) { digester.Int(7) },
			right: func(digester *Digester) { digester.Uint(7) },
			equal: true,
		},
		{
			name:  "negative int differs from uint",
			left:  func(digester *Digester) { digester.Int(-1) },
			right: func(digester *Digester) { digester.Uint(0) },
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			left, right := digestOf(t, testCase.left), digestOf(t, testCase.right)
			if testCase.equal {
				require.Equal(t, left, right)
			} else {
				require.NotEqual(t, left, right)
			}
		})
	}
}

func TestFloatBitsCanonicaliseNegativeZeroAndNaN(t *testing.T) {
	t.Parallel()
	require.Equal(t, uint64(0), Float32Bits(float32(math.Copysign(0, -1))))
	require.Equal(t, uint64(0x7FF8000000000000), Float64Bits(math.NaN()))
}

func digestOf(t *testing.T, write func(*Digester)) Digest {
	t.Helper()
	digester := NewDigester()
	digester.Begin(nil)
	write(digester)
	sum, err := digester.Sum()
	require.NoError(t, err)
	return sum
}
func TestDigesterDomainSeparation(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	digester.Begin(nil)
	digester.Uint(1)
	plain, err := digester.Sum()
	require.NoError(t, err)
	digester.Begin([]byte("app"))
	digester.Uint(1)
	withDomain, err := digester.Sum()
	require.NoError(t, err)
	require.NotEqual(t, plain, withDomain)

	digester.Begin(nil)
	digester.BeginLink(PointerKey(&plain))
	digester.Uint(1)
	digester.EndLink()
	linked, err := digester.Sum()
	require.NoError(t, err)
	require.NotEqual(t, plain, linked)
	inner := sha256.Sum256([]byte("PWKD\x01L\x04\x01"))
	require.Equal(t, sha256.Sum256(append(append([]byte("PWKD\x01R\x00"), KindLink), inner[:]...)), linked)
}

func TestDigesterSumReportsInvalidInput(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		write      func(*testing.T, *Digester)
		name       string
		wantErrors []error
	}{
		{
			name:       "invalid UTF-8 string",
			write:      func(_ *testing.T, digester *Digester) { digester.String("\xff") },
			wantErrors: []error{ErrInvalidUTF8},
		},
		{
			name:       "overlong UTF-8 map key",
			write:      func(_ *testing.T, digester *Digester) { digester.MapKey("\xc0") },
			wantErrors: []error{ErrInvalidUTF8},
		},
		{
			name:       "surrogate map key bytes",
			write:      func(_ *testing.T, digester *Digester) { digester.MapKeyBytes([]byte{0xed, 0xa0, 0x80}) },
			wantErrors: []error{ErrInvalidUTF8},
		},
		{
			name: "depth beyond the maximum",
			write: func(t *testing.T, digester *Digester) {
				digester.SetMaxDepth(3)
				require.True(t, digester.CheckDepth(3))
				require.False(t, digester.CheckDepth(4))
			},
			wantErrors: []error{ErrDepth, wire.ErrLimitExceeded},
		},
		{
			name: "link reused while it is open",
			write: func(t *testing.T, digester *Digester) {
				key := PointerKey(digester)
				digester.BeginLink(key)
				require.True(t, digester.ReuseLink(key))
				digester.EndLink()
			},
			wantErrors: []error{ErrCycle, wire.ErrCycleOrDAGBomb},
		},
		{
			name:  "link left open",
			write: func(_ *testing.T, digester *Digester) { digester.BeginLink(RecordKey(1, 2)) },
		},
		{
			name:  "link closed without being opened",
			write: func(_ *testing.T, digester *Digester) { digester.EndLink() },
		},
		{
			name: "duplicate sorted key",
			write: func(t *testing.T, digester *Digester) {
				require.Len(t, sortedOrder(digester, []string{"b", "a", "b"}), 3)
			},
			wantErrors: []error{ErrDuplicateKey, wire.ErrUnsorted},
		},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			digester := NewDigester()
			digester.Begin(nil)
			testCase.write(t, digester)
			_, err := digester.Sum()
			require.Error(t, err)
			for _, want := range testCase.wantErrors {
				require.ErrorIs(t, err, want)
			}
		})
	}
}

func TestSetMaxDepthZeroRestoresTheDefault(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	digester.SetMaxDepth(3)
	digester.SetMaxDepth(0)
	require.Equal(t, wire.DefaultMaxDepth, digester.MaxDepth())
}

func TestDigesterKeepsTheFirstFailureUntilBegin(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	digester.Begin(nil)
	digester.Fail(ErrNilValue)
	digester.Fail(ErrDepth)
	require.ErrorIs(t, digester.Err(), ErrNilValue)
	digester.Begin(nil)
	require.NoError(t, digester.Err())
}

func TestDigestErrorsWrapWireSentinels(t *testing.T) {
	t.Parallel()
	require.ErrorIs(t, ErrNilValue, wire.ErrInvalidValue)
	require.ErrorIs(t, ErrNewerRevision, wire.ErrSchemaMismatch)
	require.ErrorIs(t, errUnbalancedLink, wire.ErrInvalidValue)
	require.ErrorIs(t, errBufferState, wire.ErrInvalidValue)
}
func TestDigesterLinksMemoiseAndReuse(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	shared := node{kind: KindString, text: "shared"}
	key := PointerKey(&shared)
	digester.Begin(nil)
	digester.List(2)
	for range 2 {
		if !digester.ReuseLink(key) {
			digester.BeginLink(key)
			shared.write(digester)
			digester.EndLink()
		}
	}
	memoised, err := digester.Sum()
	require.NoError(t, err)
	expected := node{kind: KindList, children: []node{{kind: KindLink, link: &shared}, {kind: KindLink, link: &shared}}}
	require.Equal(t, referenceDigest(nil, expected), memoised)

	digester.Begin(nil)
	digester.List(2)
	digester.BeginLink(RecordKey(0, 1))
	shared.write(digester)
	digester.EndLink()
	require.True(t, digester.ReuseLink(RecordKey(0, 1)))
	require.False(t, digester.ReuseLink(RecordKey(1, 1)))
	byIndex, err := digester.Sum()
	require.NoError(t, err)
	require.Equal(t, memoised, byIndex)
}

func TestSortedKeysAndSortedOrderFollowByteOrder(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	digester.Begin(nil)
	entries := map[string]int{"b": 2, "a": 1, "é": 3, "B": 0}
	start, end := SortedKeys(digester, entries)
	var keys []string
	for position := start; position < end; position++ {
		keys = append(keys, digester.KeyAt(position))
	}
	digester.PopKeys(start)
	require.Equal(t, []string{"B", "a", "b", "é"}, keys)

	numbers := []int64{5, -3, 9}
	require.Equal(t, []int{1, 0, 2}, sortedOrder(digester, numbers))
	_, err := digester.Sum()
	require.NoError(t, err)
}

func TestAcquireReleaseResetsState(t *testing.T) {
	t.Parallel()
	digester := AcquireDigester()
	digester.SetMaxDepth(5)
	digester.BeginLink(RecordKey(0, 0))
	digester.Fail(ErrDepth)
	ReleaseDigester(digester)
	ReleaseDigester(nil)
	for range 4 {
		again := AcquireDigester()
		require.NoError(t, again.Err())
		require.Equal(t, wire.DefaultMaxDepth, again.MaxDepth())
		again.Uint(1)
		sum, err := again.Sum()
		require.NoError(t, err)
		require.Equal(t, referenceDigest(nil, node{kind: KindUint, unsigned: 1}), sum)
		ReleaseDigester(again)
	}
}

func TestReleaseDigesterTrimsOversizedScratch(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	digester.Begin(nil)
	entries := make(map[string]int, maxRetainedScratch+1)
	for index := range maxRetainedScratch + 1 {
		entries[strconv.Itoa(index)] = index
	}
	start, _ := SortedKeys(digester, entries)
	digester.PopKeys(start)
	digester.ReserveOrder(maxRetainedScratch + 1)
	for index := range maxRetainedLinks + 1 {
		digester.BeginLink(RecordKey(0, uint32(index)))
		digester.Unit()
		digester.EndLink()
	}
	for index := range maxRetainedHashes + 1 {
		digester.BeginLink(RecordKey(1, uint32(index)))
	}
	digester.reset()

	require.LessOrEqual(t, cap(digester.keys), maxRetainedScratch)
	require.LessOrEqual(t, cap(digester.order), maxRetainedScratch)
	require.LessOrEqual(t, cap(digester.spare), maxRetainedHashes)
	require.LessOrEqual(t, cap(digester.stack), maxRetainedHashes)
	require.Nil(t, digester.links)
	require.Empty(t, digester.stack)

	digester.Begin(nil)
	digester.String("hello")
	sum, err := digester.Sum()
	require.NoError(t, err)
	require.Equal(t, referenceDigest(nil, node{kind: KindString, text: "hello"}), sum)
	ReleaseDigester(digester)
}

func TestReleaseDigesterKeepsSmallScratch(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	digester.Begin(nil)
	start, _ := SortedKeys(digester, map[string]int{"a": 1, "b": 2})
	digester.ReserveOrder(4)
	digester.BeginLink(RecordKey(0, 0))
	digester.Unit()
	digester.EndLink()
	keys, order := cap(digester.keys), cap(digester.order)
	digester.reset()

	require.Equal(t, keys, cap(digester.keys))
	require.Equal(t, order, cap(digester.order))
	require.Empty(t, digester.keys)
	require.Empty(t, digester.order)
	require.NotNil(t, digester.links)
	require.Empty(t, digester.links)
	require.Zero(t, start)
	require.Equal(t, []string{"", ""}, digester.keys[:2], "released keys must not pin strings")
	ReleaseDigester(digester)
}

func TestDigesterBufferStateFailsDigest(t *testing.T) {
	t.Parallel()
	testCases := []struct {
		write func(*Digester)
		name  string
	}{
		{name: "raw", write: func(digester *Digester) { digester.raw([]byte{1}) }},
		{name: "rawString", write: func(digester *Digester) { digester.rawString("x") }},
		{name: "rawValidatedString", write: func(digester *Digester) { digester.rawValidatedString("x") }},
		{name: "writeShortString", write: func(digester *Digester) { digester.writeShortString(digester.length, "x") }},
		{name: "writeShortString with a long string", write: func(digester *Digester) {
			digester.writeShortString(0, strings.Repeat("x", asciiShortStringLimit+1))
		}},
		{name: "kindUint64", write: func(digester *Digester) { digester.kindUint64(KindFloat, 1) }},
		{name: "kindUint32", write: func(digester *Digester) { digester.kindUint32(KindRaw32, 1) }},
	}
	for _, testCase := range testCases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			digester := NewDigester()
			digester.Begin(nil)
			digester.flushed = true
			digester.length = bufferSize + 1
			testCase.write(digester)
			require.ErrorIs(t, digester.Err(), errBufferState)
			require.ErrorIs(t, digester.Err(), wire.ErrInvalidValue)
		})
	}
}

func TestPointerKeyIsTypedAndHashable(t *testing.T) {
	t.Parallel()
	first, second := new(int), new(int)
	require.Equal(t, PointerKey(first), PointerKey(first))
	require.True(t, PointerKey(first) != PointerKey(second))
	links := map[LinkKey]int{PointerKey(first): 1}
	require.Equal(t, 1, links[PointerKey(first)])
}

func TestDigesterZeroAllocations(t *testing.T) {
	if raceEnabled {
		t.Skip("allocation counts are not meaningful under the race detector")
	}
	digester := NewDigester()
	entries := map[string]string{"b": "2", "a": "1", "c": "3"}
	items := []string{"z", "y", "x"}
	long := strings.Repeat("long text ", 100)
	blob := bytes.Repeat([]byte{7}, 1500)
	pointer := new(int)
	run := func() {
		digester.Begin([]byte("domain"))
		digester.Record(9)
		digester.Field(0)
		digester.String(long)
		digester.Field(1)
		digester.Bytes(blob)
		digester.Field(2)
		digester.Float64(1.25)
		digester.Field(3)
		digester.RawFloat32(-0)
		digester.Field(4)
		start, end := SortedKeys(digester, entries)
		digester.Map(end - start)
		for position := start; position < end; position++ {
			digester.MapKey(digester.KeyAt(position))
			digester.String(entries[digester.KeyAt(position)])
		}
		digester.PopKeys(start)
		digester.Field(5)
		order := sortedOrder(digester, items)
		digester.List(len(order))
		for _, position := range order {
			digester.StringBytes([]byte(items[position]))
		}
		digester.Field(6)
		digester.List(2)
		for range 2 {
			if !digester.ReuseLink(PointerKey(pointer)) {
				digester.BeginLink(PointerKey(pointer))
				digester.Tagged(3)
				digester.Int(-9)
				digester.EndLink()
			}
		}
		digester.Field(7)
		digester.Bool(digester.CheckDepth(1))
		digester.Field(8)
		digester.Unit()
		if _, err := digester.Sum(); err != nil {
			require.NoError(t, err)
		}
	}
	run()
	require.Zero(t, testing.AllocsPerRun(100, run))

	pooled := func() {
		acquired := AcquireDigester()
		acquired.Uint(1)
		_, _ = acquired.Sum()
		ReleaseDigester(acquired)
	}
	pooled()
	require.Zero(t, testing.AllocsPerRun(100, pooled))

	pooledFor := func() {
		acquired := AcquireDigesterFor([]byte("app"), 64)
		acquired.Uint(1)
		_, _ = acquired.Sum()
		ReleaseDigester(acquired)
	}
	pooledFor()
	require.Zero(t, testing.AllocsPerRun(100, pooledFor))

	reserved := func() {
		digester.Begin(nil)
		order := digester.ReserveOrder(3)
		digester.List(len(order))
		for _, index := range order {
			digester.Uint(uint64(index))
		}
		if _, err := digester.Sum(); err != nil {
			require.NoError(t, err)
		}
	}
	reserved()
	require.Zero(t, testing.AllocsPerRun(100, reserved))
}

func TestAcquireDigesterForMatchesAConfiguredDigester(t *testing.T) {
	t.Parallel()
	domain := []byte("billing-v1")
	acquired := AcquireDigesterFor(domain, 12)
	require.Equal(t, uint32(12), acquired.MaxDepth())
	require.False(t, acquired.trustedUTF8)
	acquired.Uint(99)
	got, err := acquired.Sum()
	require.NoError(t, err)
	ReleaseDigester(acquired)

	direct := NewDigester()
	direct.SetMaxDepth(12)
	direct.Begin(domain)
	direct.Uint(99)
	want, err := direct.Sum()
	require.NoError(t, err)
	require.Equal(t, want, got)

	defaultDepth := AcquireDigesterFor(nil, 0)
	require.Equal(t, wire.DefaultMaxDepth, defaultDepth.MaxDepth())
	ReleaseDigester(defaultDepth)
}

func TestSetTrustedUTF8SkipsValidationUntilBeginOrRelease(t *testing.T) {
	t.Parallel()
	invalidShort := "a\xffb"
	invalidLong := strings.Repeat("a", 600) + "\xff" + strings.Repeat("b", 100)

	digester := NewDigester()
	digester.Begin(nil)
	digester.SetTrustedUTF8(true)
	digester.String(invalidShort)
	digester.String(invalidLong)
	digester.StringBytes([]byte(invalidShort))
	digester.MapKey(invalidShort)
	digester.MapKeyBytes([]byte(invalidLong))
	trustedSum, err := digester.Sum()
	require.NoError(t, err)
	require.NotEqual(t, Digest{}, trustedSum)

	digester.Begin(nil)
	digester.String(invalidShort)
	_, err = digester.Sum()
	require.ErrorIs(t, err, ErrInvalidUTF8)

	validText := "héllo " + strings.Repeat("abcdefgh", 90) + "🌍"
	digester.Begin(nil)
	digester.String(validText)
	validatedSum, err := digester.Sum()
	require.NoError(t, err)

	digester.Begin(nil)
	digester.SetTrustedUTF8(true)
	digester.String(validText)
	skippedSum, err := digester.Sum()
	require.NoError(t, err)
	require.Equal(t, validatedSum, skippedSum)

	pooled := AcquireDigester()
	pooled.SetTrustedUTF8(true)
	ReleaseDigester(pooled)
	next := AcquireDigester()
	next.StringBytes([]byte{0xff})
	_, err = next.Sum()
	ReleaseDigester(next)
	require.ErrorIs(t, err, ErrInvalidUTF8)
}

func TestReserveOrderReturnsNestedIdentityPermutations(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	digester.Begin(nil)
	require.Nil(t, digester.ReserveOrder(0))
	require.Nil(t, digester.ReserveOrder(-5))

	outer := digester.ReserveOrder(4)
	require.Equal(t, []int{0, 1, 2, 3}, outer)
	require.Equal(t, 4, cap(outer))
	outer[0], outer[3] = 3, 0

	inner := digester.ReserveOrder(2)
	require.Equal(t, []int{0, 1}, inner)
	require.Equal(t, 2, cap(inner))
	inner[0] = 1
	require.Equal(t, []int{3, 1, 2, 0}, outer)

	digester.Begin(nil)
	reused := digester.ReserveOrder(3)
	require.Equal(t, []int{0, 1, 2}, reused)
}

func TestSumFlushedAndUnflushedParity(t *testing.T) {
	t.Parallel()
	lengths := []int{0, 1, 15, 16, 17, 500, 501, 502, 503, 504, 505, 511, 512, 513, 1024, 1500}
	digester := NewDigester()
	for _, length := range lengths {
		payload := bytes.Repeat([]byte{'x'}, length)
		digester.Begin(nil)
		digester.Bytes(payload)
		wasFlushed := digester.flushed
		first, err := digester.Sum()
		require.NoError(t, err)
		second, err := digester.Sum()
		require.NoError(t, err)
		require.Equal(t, first, second, "Sum must be idempotent at length %d", length)

		expected := referenceDigest(nil, node{kind: KindBytes, data: payload})
		require.Equal(t, expected, first, "mismatch at length %d (flushed=%t)", length, wasFlushed)

		if !wasFlushed {
			digester.Begin(nil)
			digester.Bytes(payload)
			digester.flush()
			require.True(t, digester.flushed)
			streamed, streamErr := digester.Sum()
			require.NoError(t, streamErr)
			require.Equal(t, first, streamed, "unflushed and flushed Sum differ at length %d", length)
		}
	}

	for _, childLength := range []int{10, 500, 503, 504, 512, 800} {
		child := node{kind: KindBytes, data: bytes.Repeat([]byte{'y'}, childLength)}
		root := node{kind: KindLink, link: &child}
		digester.Begin(nil)
		root.write(digester)
		got, err := digester.Sum()
		require.NoError(t, err)
		require.Equal(t, referenceDigest(nil, root), got, "link child length %d", childLength)
	}
}

func TestUTF8ValidationAcrossChunkBoundaries(t *testing.T) {
	t.Parallel()
	digester := NewDigester()
	for _, prefixLength := range []int{0, 7, 8, 9, 15, 16, 17, 31, 32, 33, 500, 501, 502, 503, 504, 505, 511, 512} {
		prefix := strings.Repeat("a", prefixLength)
		valid := prefix + "🌍tail"
		digester.Begin(nil)
		digester.String(valid)
		fromString, err := digester.Sum()
		require.NoError(t, err, "prefixLength=%d", prefixLength)

		digester.Begin(nil)
		digester.StringBytes([]byte(valid))
		fromBytes, err := digester.Sum()
		require.NoError(t, err, "prefixLength=%d", prefixLength)
		require.Equal(t, fromString, fromBytes)
		require.Equal(t, referenceDigest(nil, node{kind: KindString, text: valid}), fromString)

		invalid := prefix + "\xf0\x9f\x8c" + "z"
		digester.Begin(nil)
		digester.String(invalid)
		_, err = digester.Sum()
		require.ErrorIs(t, err, ErrInvalidUTF8, "String prefixLength=%d", prefixLength)

		digester.Begin(nil)
		digester.StringBytes([]byte(invalid))
		_, err = digester.Sum()
		require.ErrorIs(t, err, ErrInvalidUTF8, "StringBytes prefixLength=%d", prefixLength)

		digester.Begin(nil)
		digester.MapKey(invalid)
		_, err = digester.Sum()
		require.ErrorIs(t, err, ErrInvalidUTF8, "MapKey prefixLength=%d", prefixLength)

		digester.Begin(nil)
		digester.MapKeyBytes([]byte(invalid))
		_, err = digester.Sum()
		require.ErrorIs(t, err, ErrInvalidUTF8, "MapKeyBytes prefixLength=%d", prefixLength)
	}
}

func BenchmarkDigesterSmallRecord(b *testing.B) {
	digester := NewDigester()
	b.ReportAllocs()
	for b.Loop() {
		digester.Begin(nil)
		digester.Record(3)
		digester.Field(0)
		digester.String("order-123")
		digester.Field(1)
		digester.Uint(42)
		digester.Field(2)
		digester.Float64(9.5)
		if _, err := digester.Sum(); err != nil {
			require.NoError(b, err)
		}
	}
}

func BenchmarkDigesterString4K(b *testing.B) {
	digester := NewDigester()
	text := strings.Repeat("abcdefgh", 512)
	b.SetBytes(int64(len(text)))
	b.ReportAllocs()
	for b.Loop() {
		digester.Begin(nil)
		digester.String(text)
		if _, err := digester.Sum(); err != nil {
			require.NoError(b, err)
		}
	}
}

func sortedOrder[K cmp.Ordered](digester *Digester, keys []K) []int {
	order := digester.ReserveOrder(len(keys))
	slices.SortFunc(order, func(left, right int) int { return cmp.Compare(keys[left], keys[right]) })
	for index := 1; index < len(order); index++ {
		if keys[order[index-1]] == keys[order[index]] {
			digester.Fail(ErrDuplicateKey)
			break
		}
	}
	return order
}

//rocq:generator *Digester generateWriter inputs=all
func generateWriter(shape uint8) *Digester {
	d := NewDigester()
	d.Begin(nil)
	d.SetMaxDepth(1 + uint32(shape%5))
	d.SetTrustedUTF8(shape&2 != 0)
	switch shape % 12 {
	case 1:
		d.BeginLink(RecordKey(1, 1))
	case 2:
		d.BeginLink(RecordKey(0, 0))
		d.EndLink()
	case 3:
		d.BeginLink(RecordKey(0, 0))
		d.BeginLink(RecordKey(1, 1))
		d.Fail(ErrCycle)
	case 4:
		SortedKeys(d, map[string]int{"x": 0, "y": 1})
		d.ReserveOrder(3)
	case 5:
		d.Fail(ErrDepth)
	case 6:
		d.length = bufferSize + 1
	case 7:
		d.BeginLink(RecordKey(0, 0))
		d.Unit()
		d.EndLink()
		d.BeginLink(RecordKey(1, 1))
	default:
		lengths := [...]uint{bufferSize + 17, bufferSize, bufferSize - 1, bufferSize - 4, bufferSize - 9, bufferSize - 10, bufferSize - 13}
		var data [bufferSize + 17]byte
		d.raw(data[:lengths[int(shape)%len(lengths)]-d.length])
	}
	return d
}

//rocq:generator LinkKey generateWriterKey inputs=all
func generateWriterKey(first, second bool) LinkKey {
	switch {
	case first:
		return RecordKey(1, 1)
	case second:
		return RecordKey(0, 0)
	default:
		return PointerKey(new(int))
	}
}

func generateWriterValue(shape uint8) wire.Value {
	switch shape % 9 {
	case 1:
		return wire.TimeValue(time.Unix(-9, 33).In(time.FixedZone("", 20700)))
	case 2:
		return wire.TimeValue(time.Time{})
	case 3:
		return wire.StringValue("\xff")
	case 4:
		return wire.ListValue(wire.ListValue(wire.NullValue()))
	case 5:
		return wire.MapValue(map[string]wire.Value{"a": wire.IntValue(-1), "b": wire.BoolValue(true)})
	case 6:
		return wire.FloatValue(-2.5)
	case 7:
		return wire.BytesValue([]byte{0xff})
	case 8:
		return wire.MapValue(map[string]wire.Value{"\xff": wire.UintValue(128)})
	default:
		return wire.NullValue()
	}
}

func generateWriterView(shape uint8) wire.ValueView {
	var node [wire.ValueNodeStride]byte
	switch shape % 7 {
	case 0:
		return wire.ValueView{}
	case 1, 2:
		node[0] = byte(wire.ValueTime)
		binary.LittleEndian.PutUint64(node[8:], ^uint64(0))
		if shape%7 == 2 {
			binary.LittleEndian.PutUint32(node[4:8], wire.MaxValueTimeOffset+1)
		}
	case 3:
		node[0] = byte(wire.ValueInt)
		binary.LittleEndian.PutUint64(node[8:], 129)
	case 4:
		node[0] = byte(wire.ValueBool)
		node[8] = 1
	case 5:
		node[0] = byte(wire.ValueFloat)
	case 6:
		node[0] = byte(wire.ValueList)
	}
	return wire.NewValueView(&wire.ValueTable{Nodes: node[:], NodeCount: 1}, 1)
}

//rocq:ensures result claim=P-DIGEST-GRAPH
func probeWriterRejection(shape uint8, borrowed, tooDeep bool) bool {
	d := generateWriter(shape)
	depth := d.MaxDepth()
	if tooDeep {
		depth++
	} else {
		d.Fail(ErrCycle)
	}
	err := d.Err()
	if err == nil {
		err = ErrDepth
	}
	before, length, flushed := d.buffer, d.length, d.flushed
	if borrowed {
		WriteValueView(d, generateWriterView(shape), depth)
	} else {
		WriteValue(d, generateWriterValue(shape), depth)
	}
	return errors.Is(d.Err(), err) && d.length == length && d.flushed == flushed && d.buffer == before
}

func TestDigesterWriterRejection(t *testing.T) {
	t.Parallel()
	for i := range 256 {
		for _, borrowed := range []bool{false, true} {
			for _, tooDeep := range []bool{false, true} {
				assert.True(t, probeWriterRejection(uint8(i), borrowed, tooDeep), "write after rejection for shape %d, borrowed %t, too deep %t", i, borrowed, tooDeep)
			}
		}
	}
}

//rocq:ensures result claim=P-DIGEST-CANONICAL
func probeSortedWindows(key string) bool {
	d := NewDigester()
	d.Begin(nil)
	outer := map[string]int{"π": 1, "a": 2, "\x00": 3}
	from, to := SortedKeys(d, outer)
	inner := map[string]bool{"a": true, "\u0301": true, "": true}
	inner[key] = true
	first, last := SortedKeys(d, inner)
	if from != 0 || to != len(outer) || first != to || last-first != len(inner) {
		return false
	}
	for i := first; i < last; i++ {
		if !inner[d.KeyAt(i)] || (i > first && d.KeyAt(i-1) >= d.KeyAt(i)) {
			return false
		}
	}
	keys := d.keys
	d.PopKeys(first)
	if len(d.keys) != to || d.KeyAt(0) != "\x00" || d.KeyAt(1) != "a" || d.KeyAt(2) != "π" {
		return false
	}
	for _, value := range keys[first:last] {
		if value != "" {
			return false
		}
	}
	d.PopKeys(from)
	for _, value := range keys[:to] {
		if value != "" {
			return false
		}
	}
	return len(d.keys) == 0
}

//rocq:ensures result claim=P-DIGEST-GRAPH
func probeLinkFrames(depth uint8, abandon bool) bool {
	d := NewDigester()
	d.Begin(nil)
	root := d.hash
	count := 1 + int(depth%8)
	for i := range count {
		key := RecordKey(1, uint32(i))
		if d.ReuseLink(key) {
			return false
		}
		d.BeginLink(key)
		if d.links[key].state != linkInProgress || d.flushed || string(d.buffer[:d.length]) != "PWKD\x01L" {
			return false
		}
	}
	d.Int(-1)
	frames := d.stack
	if !abandon {
		for i := count - 1; i >= 0; i-- {
			parent := d.stack[i].parent
			d.EndLink()
			if d.hash != parent || len(d.stack) != i || d.length != 1+Size || d.buffer[0] != KindLink {
				return false
			}
		}
		if !d.ReuseLink(RecordKey(1, 0)) || d.Err() != nil {
			return false
		}
	}
	d.Begin(nil)
	if d.hash != root || len(d.stack) != 0 || len(d.links) != 0 || len(d.spare) != count || d.Err() != nil {
		return false
	}
	for _, entry := range frames {
		if entry != (linkFrame{}) {
			return false
		}
	}
	spare := d.spare
	for i := range count {
		expected := spare[count-1-i]
		d.BeginLink(RecordKey(2, uint32(i)))
		if expected == nil || d.hash != expected || spare[count-1-i] != nil {
			return false
		}
	}
	return len(d.spare) == 0 && len(d.stack) == count
}

func TestDigesterScratchWindows(t *testing.T) {
	t.Parallel()
	for _, key := range []string{"", "a", "aa", "a\x00", "\u0301", "π", "😀", "\xff"} {
		assert.True(t, probeSortedWindows(key), "wrong nested key window for %q", key)
	}
	for depth := range 8 {
		for _, abandon := range []bool{false, true} {
			assert.True(t, probeLinkFrames(uint8(depth), abandon), "wrong frame restoration at depth %d, abandon %t", depth+1, abandon)
		}
	}
}

func TestDigesterWriterAllocations(t *testing.T) {
	if raceEnabled {
		t.Skip("allocation counts are not meaningful under the race detector")
	}
	owned := wire.MapValue(map[string]wire.Value{"a": digestTestSampleValue(), "b": digestTestNestedList(4)})
	table, ref := encodeDigestTestValue(t, owned)
	view := wire.NewValueView(&table, ref)
	d := NewDigester()
	for _, borrowed := range []bool{false, true} {
		got := testing.AllocsPerRun(256, func() {
			d.Begin(nil)
			if borrowed {
				WriteValueView(d, view, 1)
			} else {
				WriteValue(d, owned, 1)
			}
			if d.Err() != nil {
				panic(d.Err())
			}
		})
		assert.Zero(t, got, "nested write allocated, borrowed %t", borrowed)
	}
}

//rocq:ensures result claim=P-DIGEST-ENCODE
func probeHeaderEncoding(value uint64, free uint8, tagged bool) bool {
	d := NewDigester()
	d.Begin(nil)
	start := bufferSize - int(free%16)
	var fill [bufferSize]byte
	d.raw(fill[:start-int(d.length)])
	var header [1 + binary.MaxVarintLen64]byte
	want := header[:0]
	if tagged {
		want = append(want, 0x10)
		d.Tagged(value)
	} else {
		d.Field(value)
	}
	want = binary.AppendUvarint(want, value)
	if d.Err() != nil || d.length > bufferSize {
		return false
	}
	if !d.flushed {
		return int(d.length) == start+len(want) && bytes.Equal(d.buffer[start:d.length], want)
	}
	split := len(want) - int(d.length)
	if split < 0 || split > bufferSize-start {
		return false
	}
	return bytes.Equal(d.buffer[start:start+split], want[:split]) && bytes.Equal(d.buffer[:d.length], want[split:])
}

//rocq:ensures result claim=P-DIGEST-ENCODE
func probeHeaderCounts(count int) bool {
	d := NewDigester()
	d.Begin(nil)
	start := d.length
	d.Record(count)
	d.List(count)
	d.Map(count)
	want := make([]byte, 0, 3*(1+binary.MaxVarintLen64))
	for _, tag := range []byte{0x0f, 0x0b, 0x0c} {
		want = binary.AppendUvarint(append(want, tag), uint64(max(0, count)))
	}
	return countValueUint(count) == uint(max(0, count)) && d.Err() == nil && bytes.Equal(d.buffer[start:d.length], want)
}

func TestDigesterHeaderBoundaries(t *testing.T) {
	t.Parallel()
	for _, count := range []int{math.MinInt, -1, 0, 1, 127, 128, math.MaxInt} {
		assert.True(t, probeHeaderCounts(count), "wrong container count encoding for %d", count)
	}
	values := []uint64{^uint64(0)}
	for shift := 0; shift < 64; shift += 7 {
		limit := uint64(1) << shift
		values = append(values, limit-1, limit)
	}
	for _, value := range values {
		for free := range 16 {
			for _, tagged := range []bool{false, true} {
				assert.True(t, probeHeaderEncoding(value, uint8(free), tagged), "wrong header for %d with %d bytes left, tagged %t", value, free, tagged)
			}
		}
	}
}

//rocq:ensures result claim=P-DIGEST-CANONICAL
func probeTextScan(prefix uint8, data []byte) bool {
	input := append(bytes.Repeat([]byte{'a'}, int(prefix%64)), data...)
	ascii := true
	for _, b := range data {
		if b >= utf8.RuneSelf {
			ascii = false
			break
		}
	}
	return isAllASCII(input) == ascii && validUTF8Bytes(input) == utf8.Valid(input)
}

func TestDigesterTextScan(t *testing.T) {
	t.Parallel()
	destination := [2]byte{'x', 'y'}
	require.False(t, copyShortASCII(destination[:], "a"), "short source was accepted")
	require.Equal(t, [2]byte{'x', 'y'}, destination, "short source changed its destination")
	for _, prefix := range []uint8{0, 7, 8, 15, 16, 31, 32} {
		for pair := range 1 << 16 {
			data := []byte{byte(pair >> 8), byte(pair)}
			if !probeTextScan(prefix, data) {
				require.Failf(t, "wrong text scan", "prefix %d, bytes %x", prefix, data)
			}
		}
	}
}

//rocq:ensures result claim=P-DIGEST-ENCODE
func probeInvalidPosition(mode uint8, flushed, prior, maximum bool) bool {
	d := NewDigester()
	d.Begin(nil)
	choice := mode % 8
	if choice == 6 {
		d.BeginLink(RecordKey(0, 0))
	}
	d.flushed = flushed
	d.length = bufferSize + 1
	if maximum {
		d.length = ^uint(0)
	}
	want := errBufferState
	if prior {
		d.Fail(ErrDepth)
		want = ErrDepth
	}
	switch choice {
	case 0:
	case 1:
		d.flush()
	case 2:
		d.Unit()
	case 3:
		d.Field(1)
	case 4:
		d.Map(1)
	case 5:
		d.BeginLink(RecordKey(2, 1))
		d.Unit()
		d.EndLink()
	case 6:
		d.EndLink()
	case 7:
		d.Tagged(^uint64(0))
	}
	if choice != 0 && !errors.Is(d.Err(), want) {
		return false
	}
	for range 2 {
		sum, err := d.Sum()
		if sum != (Digest{}) || !errors.Is(err, want) || !errors.Is(d.Err(), want) {
			return false
		}
	}
	d.Begin(nil)
	d.Unit()
	_, err := d.Sum()
	return err == nil && d.Err() == nil
}

func TestDigesterInvalidPosition(t *testing.T) {
	t.Parallel()
	for mode := range 8 {
		for flags := range 8 {
			assert.True(t, probeInvalidPosition(uint8(mode), flags&1 != 0, flags&2 != 0, flags&4 != 0), "wrong position failure for writer %d, flags %d", mode, flags)
		}
	}
}

func generateOrderReservation(size int16) int {
	return int(size) % 1025
}

func TestDigesterOrderWindows(t *testing.T) {
	t.Parallel()
	d := NewDigester()
	d.Begin(nil)
	for _, size := range []int16{-32768, -1025, -1, 0, 1, 7, 31, 255, 512, 1024, 32767} {
		count := generateOrderReservation(size)
		window := d.ReserveOrder(count)
		require.Len(t, window, max(0, count), "incorrect order size for %d", count)
		require.Equal(t, len(window), cap(window), "incorrect order capacity for %d", count)
		for index, value := range window {
			require.Equal(t, index, value, "wrong initial order for %d", count)
		}
	}
}

//rocq:ensures result claim=P-DIGEST-ZEROALLOC
func probeResetStorage(size, next uint8) bool {
	d := NewDigester()
	d.Begin(nil)
	for pass, count := range []int{1 + int(size), 1 + int(next)} {
		order := d.ReserveOrder(count)
		order[0] = -1
		SortedKeys(d, map[string]int{"x": 0, "y": 1})
		d.BeginLink(RecordKey(1, uint32(pass)))
		d.Fail(ErrCycle)
		if pass == 0 {
			d.Begin(nil)
		} else {
			d.reset()
		}
		if len(d.keys) != 0 || len(d.order) != 0 || d.Err() != nil || len(d.links) != 0 || len(d.stack) != 0 {
			return false
		}
		for _, key := range d.keys[:cap(d.keys)] {
			if key != "" {
				return false
			}
		}
	}
	for _, slot := range d.order[:cap(d.order)] {
		if slot != 0 {
			return false
		}
	}
	return true
}

func TestDigesterResetStorage(t *testing.T) {
	t.Parallel()
	for _, sizes := range [][2]uint8{{0, 0}, {1, 127}, {255, 3}, {63, 63}, {1, 0}} {
		assert.True(t, probeResetStorage(sizes[0], sizes[1]), "stale entries with sizes %v", sizes)
	}
}

func TestDigesterScalarAllocations(t *testing.T) {
	if raceEnabled {
		t.Skip("allocation counts are not meaningful under the race detector")
	}
	d := NewDigester()
	raw := bytes.Repeat([]byte("πx"), 2*bufferSize)
	text := string(raw)
	key := RecordKey(2, 7)
	for _, trusted := range []bool{false, true} {
		got := testing.AllocsPerRun(128, func() {
			d.Begin(nil)
			d.SetTrustedUTF8(trusted)
			d.Record(2)
			d.Field(0)
			d.List(10)
			d.Unit()
			d.Bool(true)
			d.Uint(math.MaxUint64)
			d.Int(math.MinInt64)
			d.Float32(1.25)
			d.Float64(2.5)
			d.RawFloat32(3.75)
			d.RawFloat64(4.5)
			d.Time(-127, 19800)
			d.Tagged(128)
			d.Bytes(raw)
			d.Field(math.MaxUint64)
			d.Map(3)
			d.MapKey("a")
			d.String(text)
			d.MapKeyBytes([]byte("b"))
			d.StringBytes(raw)
			d.MapKey("c")
			d.List(2)
			d.BeginLink(key)
			d.Record(0)
			d.EndLink()
			if !d.ReuseLink(key) {
				panic("link was not memoised")
			}
			if _, err := d.Sum(); err != nil {
				panic(err)
			}
		})
		assert.Zero(t, got, "warmed writer allocated, trusted %t", trusted)
	}
}

type pointerRecord struct {
	payload []byte
}

type otherPointerRecord pointerRecord

//rocq:ensures result claim=P-DIGEST-GRAPH
func probePointerKey(value uint8, missing bool) bool {
	first := &pointerRecord{payload: []byte{value}}
	copyOfFirst := *first
	if missing {
		first = nil
	}
	other := (*otherPointerRecord)(first)
	key, differentType := PointerKey(first), PointerKey(other)
	if key.pointer != first || differentType.pointer != other || key.record != 0 || differentType.record != 0 {
		return false
	}
	links := map[LinkKey]int{
		key: 1, differentType: 2, PointerKey(&copyOfFirst): 3, RecordKey(0, 0): 4,
	}
	if first != nil {
		first.payload = nil
	}
	return len(links) == 4 && links[PointerKey(first)] == 1 && links[PointerKey(other)] == 2 &&
		links[PointerKey(&copyOfFirst)] == 3 && links[RecordKey(0, 0)] == 4
}

func TestDigesterPointerIdentity(t *testing.T) {
	t.Parallel()
	for value := range 256 {
		for _, missing := range []bool{false, true} {
			require.True(t, probePointerKey(uint8(value), missing), "wrong key identity for pointer value %d, missing %t", value, missing)
		}
	}
}

func TestDigesterPointerKeyAllocations(t *testing.T) {
	row := &pointerRecord{payload: []byte("record")}
	other := (*otherPointerRecord)(row)
	links := map[LinkKey]int{PointerKey(row): 1, PointerKey(other): 2}
	got := testing.AllocsPerRun(256, func() {
		if links[PointerKey(row)] != 1 || links[PointerKey(other)] != 2 {
			panic("pointer identity changed")
		}
	})
	assert.Zero(t, got, "pointer keys allocated")
}

func TestReleaseZeroDigesterDoesNotPoisonPool(t *testing.T) {
	ReleaseDigester(&Digester{})
	d := AcquireDigester()
	defer ReleaseDigester(d)
	d.Begin(nil)
	d.Bytes(make([]byte, 1024))
	_, err := d.Sum()
	require.NoError(t, err)
}

type failingHash struct {
	hash.Hash
}

func (failingHash) Write([]byte) (int, error) {
	return 0, io.ErrShortWrite
}

func TestDigesterRecordsHashWriteFailure(t *testing.T) {
	t.Parallel()
	d := NewDigester()
	d.hash = failingHash{Hash: d.hash}
	d.Begin(nil)
	d.Bytes(make([]byte, 2*bufferSize))
	require.ErrorIs(t, d.Err(), io.ErrShortWrite)
	sum, err := d.Sum()
	require.ErrorIs(t, err, io.ErrShortWrite)
	require.Zero(t, sum, "a failed digest must not expose a partial sum")
}
