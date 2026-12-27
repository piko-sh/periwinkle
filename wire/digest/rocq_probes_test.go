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

package digest

import (
	"bytes"
	"encoding/hex"
	"errors"
	"math"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/wire"
)

//rocq:ensures result claim=P-DIGEST-CANONICAL
func probeIntMatchesUintForNonNegative(value int64) bool {
	if value < 0 {
		return true
	}
	d := NewDigester()
	d.Begin(nil)
	d.Int(value)
	fromInt, intErr := d.Sum()
	if intErr != nil {
		return false
	}
	d.Begin(nil)
	d.Uint(uint64(value))
	fromUint, uintErr := d.Sum()
	return uintErr == nil && fromInt == fromUint
}

//rocq:ensures result claim=P-DIGEST-CANONICAL
func probeCanonicalFloatZeroAndNaN(payload uint32) bool {
	d := NewDigester()
	negativeZero := math.Copysign(0, -1)

	d.Begin(nil)
	d.Float64(0)
	posZeroSum, err := d.Sum()
	if err != nil {
		return false
	}
	d.Begin(nil)
	d.Float64(negativeZero)
	negZeroSum, err := d.Sum()
	if err != nil || posZeroSum != negZeroSum {
		return false
	}
	d.Begin(nil)
	d.Float32(float32(negativeZero))
	f32NegZeroSum, err := d.Sum()
	if err != nil || posZeroSum != f32NegZeroSum {
		return false
	}

	d.Begin(nil)
	d.RawFloat64(0)
	rawPosZero, err := d.Sum()
	if err != nil {
		return false
	}
	d.Begin(nil)
	d.RawFloat64(negativeZero)
	rawNegZero, err := d.Sum()
	if err != nil || rawPosZero == rawNegZero {
		return false
	}

	nanBits := uint64(0x7FF0000000000000) | uint64(payload|1)
	signedNaNBits := nanBits | (uint64(1) << 63)

	d.Begin(nil)
	d.Float64(math.NaN())
	canonicalNaN, err := d.Sum()
	if err != nil {
		return false
	}
	d.Begin(nil)
	d.Float64(math.Float64frombits(nanBits))
	altNaN, err := d.Sum()
	if err != nil || canonicalNaN != altNaN {
		return false
	}
	d.Begin(nil)
	d.Float64(math.Float64frombits(signedNaNBits))
	signedNaN, err := d.Sum()
	if err != nil || canonicalNaN != signedNaN {
		return false
	}
	d.Begin(nil)
	d.Float32(math.Float32frombits(uint32(0x7FC00000) | (payload & 0x003FFFFF)))
	f32NaN, err := d.Sum()
	return err == nil && canonicalNaN == f32NaN
}

//rocq:ensures result claim=P-DIGEST-GRAPH
func probeCycleError(table, index uint32) bool {
	d := NewDigester()
	d.Begin(nil)
	key := RecordKey(table, index)
	d.BeginLink(key)
	reused := d.ReuseLink(key)
	d.EndLink()
	sum, err := d.Sum()
	return reused && sum == Digest{} && errors.Is(err, ErrCycle) && errors.Is(err, wire.ErrCycleOrDAGBomb)
}

//rocq:ensures result claim=P-DIGEST-GRAPH
func probeDepthLimit(limit uint32) bool {
	if limit == 0 || limit == math.MaxUint32 {
		limit = 4
	}
	d := NewDigester()
	d.SetMaxDepth(limit)
	d.Begin(nil)
	if !d.CheckDepth(limit) {
		return false
	}
	if d.CheckDepth(limit + 1) {
		return false
	}
	sum, err := d.Sum()
	return sum == Digest{} && errors.Is(err, ErrDepth) && errors.Is(err, wire.ErrLimitExceeded)
}

//rocq:ensures result claim=P-DIGEST-CANONICAL
func probeInvalidUTF8Error(prefixLen uint16) bool {
	prefix := bytes.Repeat([]byte{'a'}, int(prefixLen%600))
	invalid := append(prefix, 0xff, 'z')
	d := NewDigester()

	d.Begin(nil)
	d.String(string(invalid))
	if _, err := d.Sum(); !errors.Is(err, ErrInvalidUTF8) {
		return false
	}

	d.Begin(nil)
	d.StringBytes(invalid)
	if _, err := d.Sum(); !errors.Is(err, ErrInvalidUTF8) {
		return false
	}

	d.Begin(nil)
	d.MapKey(string(invalid))
	if _, err := d.Sum(); !errors.Is(err, ErrInvalidUTF8) {
		return false
	}

	d.Begin(nil)
	d.MapKeyBytes(invalid)
	_, err := d.Sum()
	return errors.Is(err, ErrInvalidUTF8) && errors.Is(err, wire.ErrInvalidUTF8)
}

//rocq:ensures result claim=P-DIGEST-CANONICAL
func probeDuplicateKeyError(duplicate uint64) bool {
	values := []uint64{duplicate + 1, duplicate, duplicate}
	d := NewDigester()
	d.Begin(nil)
	order := sortedOrder(d, values)
	sum, err := d.Sum()
	return len(order) == len(values) && sum == Digest{} && errors.Is(err, ErrDuplicateKey) && errors.Is(err, wire.ErrUnsorted)
}

//rocq:ensures result claim=P-DIGEST-GRAPH
func probeUnbalancedLinkError(table, index uint32) bool {
	d := NewDigester()
	d.Begin(nil)
	d.BeginLink(RecordKey(table, index))
	sum, err := d.Sum()
	if sum != (Digest{}) || !errors.Is(err, errUnbalancedLink) {
		return false
	}

	d.Begin(nil)
	d.EndLink()
	sum, err = d.Sum()
	return sum == (Digest{}) && errors.Is(err, errUnbalancedLink)
}

//rocq:ensures result claim=P-DIGEST-ZEROALLOC
func probeReuseIdempotenceAfterReset(value uint64, payloadLen uint16) bool {
	d := NewDigester()
	payload := bytes.Repeat([]byte{'m'}, int(payloadLen%1200))

	d.Begin(nil)
	d.Record(2)
	d.Field(0)
	d.Uint(value)
	d.Field(1)
	d.Bytes(payload)
	baseline, err := d.Sum()
	if err != nil {
		return false
	}

	d.Begin([]byte("dirty-domain"))
	d.SetTrustedUTF8(true)
	d.Bytes(bytes.Repeat([]byte{'z'}, bufferSize+64))
	d.BeginLink(RecordKey(1, 1))
	startKeys, _ := SortedKeys(d, map[string]int{"b": 1, "a": 2})
	_ = startKeys
	_ = d.ReserveOrder(3)
	d.Fail(ErrDepth)

	d.Begin(nil)
	if d.Err() != nil || d.flushed || d.trustedUTF8 {
		return false
	}
	d.Record(2)
	d.Field(0)
	d.Uint(value)
	d.Field(1)
	d.Bytes(payload)
	afterReset, err := d.Sum()
	return err == nil && afterReset == baseline
}

//rocq:ensures result claim=P-DIGEST-CANONICAL
func probeTrustedUTF8ToggleAndReset(prefixLen uint8) bool {
	invalid := append(bytes.Repeat([]byte{'k'}, int(prefixLen)), 0xfe)
	d := NewDigester()

	d.Begin(nil)
	d.SetTrustedUTF8(true)
	d.String(string(invalid))
	d.StringBytes(invalid)
	if _, err := d.Sum(); err != nil {
		return false
	}

	d.Begin(nil)
	d.String(string(invalid))
	_, err := d.Sum()
	return errors.Is(err, ErrInvalidUTF8)
}

//rocq:ensures result claim=P-DIGEST-ENCODE
func probeAcquireDigesterFor(domain []byte, maxDepth uint32, value uint64) bool {
	acquired := AcquireDigesterFor(domain, maxDepth)
	expectedDepth := maxDepth
	if expectedDepth == 0 {
		expectedDepth = wire.DefaultMaxDepth
	}
	if acquired.MaxDepth() != expectedDepth {
		ReleaseDigester(acquired)
		return false
	}
	acquired.Uint(value)
	got, gotErr := acquired.Sum()
	ReleaseDigester(acquired)

	direct := NewDigester()
	direct.SetMaxDepth(maxDepth)
	direct.Begin(domain)
	direct.Uint(value)
	want, wantErr := direct.Sum()
	return gotErr == nil && wantErr == nil && got == want
}

//rocq:ensures result claim=P-DIGEST-ENCODE
func probeUnflushedMatchesFlushedSum(length uint16) bool {
	payload := bytes.Repeat([]byte{'p'}, int(length%480))
	d := NewDigester()
	d.Begin(nil)
	d.Bytes(payload)
	if d.flushed {
		return false
	}
	unflushed, err := d.Sum()
	if err != nil {
		return false
	}

	d.Begin(nil)
	d.Bytes(payload)
	d.flush()
	if !d.flushed {
		return false
	}
	flushed, err := d.Sum()
	return err == nil && unflushed == flushed
}

//rocq:ensures result claim=P-DIGEST-CANONICAL
func probeFloatBitsMatchWireCanonical(f64 float64, f32 float32) bool {
	return Float64Bits(f64) == wire.CanonicalF64Bits(f64) &&
		Float32Bits(f32) == wire.CanonicalF64Bits(float64(f32))
}

//rocq:isolates secret secretText claim=P-DIGEST-ZEROALLOC
func probeIsolatesDigesterPool(secret uint64, secretText string, flushFirst bool) string {
	writer := AcquireDigester()
	writer.Begin([]byte("tenant-secret-" + secretText))
	writer.SetTrustedUTF8(true)
	writer.SetMaxDepth(12)
	writer.Record(3)
	writer.Field(0)
	writer.Uint(secret)
	writer.Field(1)
	writer.String(secretText)
	writer.Field(2)
	if flushFirst {
		writer.Bytes(bytes.Repeat([]byte{'x'}, bufferSize+64))
	} else {
		writer.Bytes([]byte(secretText))
	}
	writer.BeginLink(RecordKey(1, uint32(secret)))
	_, _ = SortedKeys(writer, map[string]int{"secret-" + secretText: 1, "b": 2})
	_ = writer.ReserveOrder(4)
	writer.Fail(ErrDepth)
	ReleaseDigester(writer)

	reader := AcquireDigester()
	defer ReleaseDigester(reader)
	reader.Begin([]byte("public-domain"))
	reader.Record(2)
	reader.Field(0)
	reader.Uint(7)
	reader.Field(1)
	reader.String("public")
	sum, err := reader.Sum()
	if err != nil {
		return "err:" + err.Error()
	}
	return hex.EncodeToString(sum[:])
}

//rocq:equiv extern:pwkd1 claim=P-DIGEST-CANONICAL
func probeEquivPWKD1(
	domain []byte,
	flag bool,
	signedValue int64,
	unsignedValue uint64,
	floatBits uint64,
	raw32Bits uint32,
	text string,
	payload []byte,
) ([]byte, error) {
	d := AcquireDigester()
	defer ReleaseDigester(d)

	d.Begin(domain)
	d.Record(11)

	d.Field(0)
	d.Unit()

	d.Field(1)
	d.Bool(flag)

	d.Field(2)
	d.Int(signedValue)

	d.Field(3)
	d.Uint(unsignedValue)

	d.Field(4)
	d.Float64(math.Float64frombits(floatBits))

	d.Field(5)
	d.RawFloat32(math.Float32frombits(raw32Bits))

	d.Field(6)
	d.RawFloat64(math.Float64frombits(floatBits))

	d.Field(7)
	d.String(text)

	d.Field(8)
	d.Bytes(payload)

	d.Field(9)
	d.List(2)
	d.Tagged(7)
	d.Uint(unsignedValue)
	linkKey := RecordKey(1, 0)
	if !d.ReuseLink(linkKey) {
		d.BeginLink(linkKey)
		d.Record(1)
		d.Field(0)
		d.Bool(!flag)
		d.EndLink()
	}

	d.Field(10)
	d.Map(2)
	d.MapKey("a")
	d.Int(1)
	d.MapKey("b")
	d.Int(2)

	sum, err := d.Sum()
	if err != nil {
		return nil, err
	}
	output := make([]byte, len(sum))
	copy(output, sum[:])
	return output, nil
}

//rocq:equiv extern:pwkd1#tree compare=err-class claim=P-DIGEST-VECTORS,P-DIGEST-ENCODE
func probeEquivPWKD1Tree(
	domain []byte,
	ops []byte,
	signedValue int64,
	unsignedValue uint64,
	floatBits uint64,
	raw32Bits uint32,
	text string,
	payload []byte,
	longRepeat uint16,
	linkMode uint8,
) ([]byte, error) {
	const maxTreeOps = 16
	d := AcquireDigester()
	defer ReleaseDigester(d)

	d.SetMaxDepth(4)
	d.Begin(domain)
	d.Record(3)

	count := min(len(ops), maxTreeOps)
	d.Field(0)
	d.List(count)
	for index := range count {
		switch ops[index] % 15 {
		case 0:
			d.Unit()
		case 1:
			d.Bool(false)
		case 2:
			d.Bool(true)
		case 3:
			d.Uint(unsignedValue + uint64(index))
		case 4:
			d.Int(signedValue ^ int64(index))
		case 5:
			d.Float64(math.Float64frombits(floatBits))
		case 6:
			d.Float32(math.Float32frombits(raw32Bits))
		case 7:
			d.RawFloat32(math.Float32frombits(raw32Bits))
		case 8:
			d.RawFloat64(math.Float64frombits(floatBits))
		case 9:
			d.String(text)
		case 10:
			d.Bytes(payload)
		case 11:
			d.Tagged(uint64(index) + 1)
			d.Uint(unsignedValue)
		case 12:
			entries := map[string]int64{"z": signedValue, "a": 1}
			entries[text] = 2
			start, end := SortedKeys(d, entries)
			d.Map(end - start)
			for position := start; position < end; position++ {
				key := d.KeyAt(position)
				d.MapKey(key)
				d.Int(entries[key])
			}
			d.PopKeys(start)
		case 13:
			d.Record(2)
			d.Field(0)
			d.Bool(index%2 == 0)
			d.Field(2)
			d.Bytes(payload)
		default:
			slot := uint32(index % 3)
			key := RecordKey(1, slot)
			if !d.ReuseLink(key) {
				d.BeginLink(key)
				d.Record(1)
				d.Field(0)
				d.Uint(uint64(slot) ^ unsignedValue)
				d.EndLink()
			}
		}
	}

	d.Field(1)
	big := bytes.Repeat([]byte{'A' + byte(linkMode%26)}, int(longRepeat%640))
	d.Bytes(big)

	d.Field(2)
	switch linkMode % 6 {
	case 0:
		keyOuter := RecordKey(2, 0)
		keyInner := RecordKey(2, 1)
		d.List(3)
		if !d.ReuseLink(keyOuter) {
			d.BeginLink(keyOuter)
			d.Record(1)
			d.Field(0)
			if !d.ReuseLink(keyInner) {
				d.BeginLink(keyInner)
				d.Record(1)
				d.Field(0)
				d.Uint(unsignedValue)
				d.EndLink()
			}
			d.EndLink()
		}
		if !d.ReuseLink(keyOuter) {
			d.Unit()
		}
		if !d.ReuseLink(keyInner) {
			d.Unit()
		}
	case 1:
		cycleKey := RecordKey(3, 0)
		d.BeginLink(cycleKey)
		d.ReuseLink(cycleKey)
		d.EndLink()
	case 2:
		d.BeginLink(RecordKey(9, 1))
		d.Uint(1)
	case 3:
		d.EndLink()
	case 4:
		_ = d.CheckDepth(5)
		d.Unit()
	default:
		values := []uint64{unsignedValue, unsignedValue}
		sortedOrder(d, values)
		d.Unit()
	}

	sum, err := d.Sum()
	if err != nil {
		return nil, err
	}
	output := make([]byte, len(sum))
	copy(output, sum[:])
	return output, nil
}

func buildProbeDynamicValue(
	kindPick uint8,
	flag bool,
	signedValue int64,
	unsignedValue uint64,
	floatBits uint64,
	offsetRaw int32,
	text string,
	payload []byte,
) wire.Value {
	switch kindPick % 10 {
	case 0:
		return wire.NullValue()
	case 1:
		return wire.BoolValue(flag)
	case 2:
		return wire.IntValue(signedValue)
	case 3:
		return wire.UintValue(unsignedValue)
	case 4:
		return wire.FloatValue(math.Float64frombits(floatBits))
	case 5:
		return wire.StringValue(text)
	case 6:
		return wire.BytesValue(payload)
	case 7:
		offset := offsetRaw % (wire.MaxValueTimeOffset + 1)
		return wire.TimeValue(time.Unix(0, signedValue).In(time.FixedZone("", int(offset))))
	case 8:
		return wire.ListValue(
			wire.NullValue(),
			wire.BoolValue(flag),
			wire.IntValue(signedValue),
			wire.UintValue(unsignedValue),
			wire.StringValue(text),
		)
	default:
		entries := map[string]wire.Value{
			"a": wire.NullValue(),
			"b": wire.IntValue(signedValue),
			"c": wire.BytesValue(payload),
		}
		if text != "" {
			entries[text] = wire.BoolValue(flag)
		}
		return wire.MapValue(entries)
	}
}

func probeWriteValueOwned(
	kindPick uint8,
	flag bool,
	signedValue int64,
	unsignedValue uint64,
	floatBits uint64,
	offsetRaw int32,
	text string,
	payload []byte,
	depthLimit uint8,
) ([]byte, error) {
	value := buildProbeDynamicValue(kindPick, flag, signedValue, unsignedValue, floatBits, offsetRaw, text, payload)
	maxDepth := uint32(depthLimit%4) + 1
	d := AcquireDigesterFor([]byte("pwkd1.value"), maxDepth)
	defer ReleaseDigester(d)
	WriteValue(d, value, 1)
	sum, err := d.Sum()
	if err != nil {
		return nil, err
	}
	out := make([]byte, len(sum))
	copy(out, sum[:])
	return out, nil
}

//rocq:equiv probeWriteValueOwned compare=err-class claim=P-DIGEST-PATHS
func probeWriteValueView(
	kindPick uint8,
	flag bool,
	signedValue int64,
	unsignedValue uint64,
	floatBits uint64,
	offsetRaw int32,
	text string,
	payload []byte,
	depthLimit uint8,
) ([]byte, error) {
	value := buildProbeDynamicValue(kindPick, flag, signedValue, unsignedValue, floatBits, offsetRaw, text, payload)
	maxDepth := uint32(depthLimit%4) + 1
	table, ref, err := buildDigestTestValue(value)
	if err != nil {
		return nil, err
	}
	view := wire.NewValueView(&table, ref)
	d := AcquireDigesterFor([]byte("pwkd1.value"), maxDepth)
	defer ReleaseDigester(d)
	WriteValueView(d, view, 1)
	sum, err := d.Sum()
	if err != nil {
		return nil, err
	}
	out := make([]byte, len(sum))
	copy(out, sum[:])
	return out, nil
}

func TestRocqProbes(t *testing.T) {
	t.Parallel()

	for _, value := range []float64{0, math.Copysign(0, -1), 1.5, -42.25, math.NaN(), math.Inf(1), math.Inf(-1)} {
		require.True(t, probeFloatBitsMatchWireCanonical(value, float32(value)))
	}

	for _, value := range []int64{0, 1, 127, 128, 65535, math.MaxInt64, -1} {
		require.True(t, probeIntMatchesUintForNonNegative(value), "value=%d", value)
	}
	for _, payload := range []uint32{0, 1, 0x123456, 0xFFFFFFFF} {
		require.True(t, probeCanonicalFloatZeroAndNaN(payload), "payload=%#x", payload)
	}
	require.True(t, probeCycleError(0, 0))
	require.True(t, probeCycleError(3, 42))
	for _, limit := range []uint32{0, 1, 8, 256} {
		require.True(t, probeDepthLimit(limit), "limit=%d", limit)
	}
	for _, prefixLen := range []uint16{0, 4, 15, 16, 32, 505, 512} {
		require.True(t, probeInvalidUTF8Error(prefixLen), "prefixLen=%d", prefixLen)
	}
	require.True(t, probeDuplicateKeyError(0))
	require.True(t, probeDuplicateKeyError(999))
	require.True(t, probeUnbalancedLinkError(2, 7))
	for _, payloadLen := range []uint16{0, 12, 504, 700} {
		require.True(t, probeReuseIdempotenceAfterReset(42, payloadLen), "payloadLen=%d", payloadLen)
	}
	for _, prefixLen := range []uint8{0, 5, 16, 40} {
		require.True(t, probeTrustedUTF8ToggleAndReset(prefixLen), "prefixLen=%d", prefixLen)
	}
	require.True(t, probeAcquireDigesterFor(nil, 0, 7))
	require.True(t, probeAcquireDigesterFor([]byte("domain-a"), 16, 12345))
	for _, length := range []uint16{0, 1, 16, 127, 128, 479} {
		require.True(t, probeUnflushedMatchesFlushedSum(length), "length=%d", length)
	}
	require.Equal(t, probeIsolatesDigesterPool(0x5EC1E7A1, "alpha", false), probeIsolatesDigesterPool(0x1BADC0DE, "omega", false))
	require.Equal(t, probeIsolatesDigesterPool(0x5EC1E7A1, "alpha", true), probeIsolatesDigesterPool(0x1BADC0DE, "omega", true))

	sum, err := probeEquivPWKD1([]byte("domain"), true, -42, math.MaxUint64, math.Float64bits(math.Copysign(0, -1)), 0x7fc00001, "hello", []byte{0x00, 0xff})
	require.NoError(t, err)
	require.Equal(t, "75e99002763c91fb9cfe2b4918fb93b7c53cd7cd4f57ef2d6bb4db741e793d7c", hex.EncodeToString(sum))
	_, err = probeEquivPWKD1(nil, false, 0, 0, 0, 0, string([]byte{0xff}), nil)
	require.ErrorIs(t, err, ErrInvalidUTF8)

	allOps := []byte{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 14}
	treeSum, err := probeEquivPWKD1Tree([]byte("dom"), allOps, -42, 99, 9223372036854775808, 2147483648, "hello", []byte{0x00, 0xff}, 580, 0)
	require.NoError(t, err)
	require.Equal(t, "390eebedcb59a7d30883ade4b5727df4ee54e4f2e572e73e17fa081963e5de3d", hex.EncodeToString(treeSum))

	_, err = probeEquivPWKD1Tree([]byte("dom"), []byte{9}, 0, 0, 0, 0, string([]byte{0xff}), nil, 0, 0)
	require.ErrorIs(t, err, ErrInvalidUTF8)
	_, err = probeEquivPWKD1Tree([]byte("dom"), nil, 0, 0, 0, 0, "ok", nil, 0, 1)
	require.ErrorIs(t, err, ErrCycle)
	_, err = probeEquivPWKD1Tree([]byte("dom"), nil, 0, 0, 0, 0, "ok", nil, 0, 2)
	require.ErrorIs(t, err, errUnbalancedLink)
	_, err = probeEquivPWKD1Tree([]byte("dom"), nil, 0, 0, 0, 0, "ok", nil, 0, 3)
	require.ErrorIs(t, err, errUnbalancedLink)
	_, err = probeEquivPWKD1Tree([]byte("dom"), nil, 0, 0, 0, 0, "ok", nil, 0, 4)
	require.ErrorIs(t, err, ErrDepth)
	_, err = probeEquivPWKD1Tree([]byte("dom"), nil, 0, 0, 0, 0, "ok", nil, 0, 5)
	require.ErrorIs(t, err, ErrDuplicateKey)

	for kindPick := range uint8(10) {
		for depthLimit := range uint8(3) {
			ownedSum, ownedErr := probeWriteValueOwned(kindPick, true, -17, 99, math.Float64bits(math.Copysign(0, -1)), 3600, "k", []byte{1, 2}, depthLimit)
			viewSum, viewErr := probeWriteValueView(kindPick, true, -17, 99, math.Float64bits(math.Copysign(0, -1)), 3600, "k", []byte{1, 2}, depthLimit)
			if ownedErr != nil {
				require.Error(t, viewErr)
			} else {
				require.NoError(t, viewErr)
				require.Equal(t, ownedSum, viewSum, "kind=%d depth=%d", kindPick, depthLimit)
			}
		}
	}
}
