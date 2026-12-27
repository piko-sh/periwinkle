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
	"errors"
	"math"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

type conversionOctet uint8
type conversionOctets [4]conversionOctet
type conversionOctetSlice []conversionOctet

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionOctets(shape, first, last uint8) bool {
	defer func() { _ = recover() }()
	octets := conversionOctets{conversionOctet(first), 0, 255, conversionOctet(last)}
	var source any
	switch shape % 4 {
	case 0:
		source = octets
	case 1:
		source = &octets
	case 2:
		source = octets[:]
	default:
		source = conversionOctetSlice(octets[:])
	}
	converted, err := ValueFromAny(source, WithValueMaxNodes(1))
	if err != nil {
		return false
	}
	octets[0] ^= 255
	octets[3] ^= 255
	data, ok := converted.AsBytes()
	return ok && bytes.Equal(data, []byte{first, 0, 255, last})
}

type conversionText struct{ data string }

func (v *conversionText) MarshalText() ([]byte, error) { return []byte(v.data), nil }

type conversionTextSlice []string

func (v conversionTextSlice) MarshalText() ([]byte, error) { return []byte("slice"), nil }

type conversionTextMap map[string]int

func (v conversionTextMap) MarshalText() ([]byte, error) { return []byte("map"), nil }

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionInterface(shape uint8) bool {
	defer func() { _ = recover() }()
	instant := time.Unix(42, 123).UTC()
	var input any
	var want ValueKind
	switch shape % 6 {
	case 0:
		input, want = instant, ValueTime
	case 1:
		input, want = &instant, ValueTime
	case 2:
		input, want = (*conversionText)(nil), ValueNull
	case 3:
		input, want = (*time.Time)(nil), ValueNull
	case 4:
		input, want = &conversionText{"text"}, ValueString
	default:
		input, want = (*time.Duration)(nil), ValueNull
	}
	v, err := ValueFromAny(&input)
	if err != nil || v.Kind() != want {
		return false
	}
	if want == ValueTime {
		got, ok := v.AsTime()
		return ok && got.Equal(instant)
	}
	if want == ValueString {
		got, ok := v.AsString()
		return ok && got == "text"
	}
	return true
}

//rocq:ensures result claim=P-VALUE-CONVERT
func probeConversionNilDepth(shape uint8, asNull bool) bool {
	var input any
	var container ValueKind
	switch shape % 7 {
	case 0:
		input, container = []any(nil), ValueList
	case 1:
		input, container = map[string]any(nil), ValueMap
	case 2:
		input, container = []int(nil), ValueList
	case 3:
		input, container = map[string]int(nil), ValueMap
	case 4:
		input, container = conversionTextSlice(nil), ValueList
	case 5:
		input, container = conversionTextMap(nil), ValueMap
	default:
		input, container = []byte(nil), ValueBytes
	}
	options := []ValueOption{WithValueMaxDepth(1), WithValueNilAsNull(asNull)}
	root, err := ValueFromAny(input, options...)
	want := container
	if asNull {
		want = ValueNull
	}
	if err != nil || root.Kind() != want {
		return false
	}
	nested, err := ValueFromAny([]any{input}, options...)
	if want == ValueList || want == ValueMap {
		return nested.Kind() == ValueNull && errors.Is(err, ErrValueTooDeep) && errors.Is(err, ErrLimitExceeded)
	}
	if err != nil {
		return false
	}
	items, ok := nested.AsList()
	if !ok || len(items) != 1 || items[0].Kind() != want {
		return false
	}
	_, err = nested.ToAny(options...)
	return err == nil
}

func TestValueConvertBoundaryKinds(t *testing.T) {
	t.Parallel()
	for n := range uint8(4) {
		assert.True(t, probeConversionOctets(n, 1, 254), "wrong byte conversion for shape %d", n)
	}
	for n := range uint8(6) {
		assert.True(t, probeConversionInterface(n), "wrong interface conversion for shape %d", n)
	}
	for n := range uint8(7) {
		for _, asNull := range []bool{false, true} {
			assert.True(t, probeConversionNilDepth(n, asNull), "wrong nil container for shape %d, as null %t", n, asNull)
		}
	}
}

func TestValueConvertCounterBound(t *testing.T) {
	t.Parallel()
	options := valueOptions{maxNodes: math.MaxInt}
	outbound := valueConverter{options: options, nodes: math.MaxInt}
	err := outbound.countNode()
	require.ErrorIs(t, err, ErrValueTooManyNodes)
	require.Equal(t, math.MaxInt, outbound.nodes)
	inbound := valueConverter{options: options, nodes: math.MaxInt}
	_, err = inbound.convert(nil, 0)
	require.ErrorIs(t, err, ErrValueTooManyNodes)
	require.Equal(t, math.MaxInt, inbound.nodes)
}
