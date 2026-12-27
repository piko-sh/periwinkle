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
	"encoding"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"reflect"
	"time"
)

const (
	// DefaultValueMaxDepth sets the default nesting limit for lists and maps.
	DefaultValueMaxDepth = 128

	// MaxValueMaxDepth caps the nesting limit set by WithValueMaxDepth.
	MaxValueMaxDepth = 4096

	// DefaultValueMaxNodes sets the default limit on values per conversion.
	DefaultValueMaxNodes = 1 << 20

	// MaxValueMaxNodes caps the node limit set by WithValueMaxNodes.
	MaxValueMaxNodes = math.MaxUint32

	// maxPointerIndirections bounds chained or cyclic pointer and interface dereferences.
	maxPointerIndirections = 64

	// valueTooManyNodesFormat formats ErrValueTooManyNodes with the active node cap.
	valueTooManyNodesFormat = "%w: more than %d"

	// valueIndexErrorFormat adds the failing list index to a conversion error.
	valueIndexErrorFormat = "index %d: %w"

	// valueKeyErrorFormat adds the failing map key to a conversion error.
	valueKeyErrorFormat = "key %q: %w"
)

var (
	// ErrValueUnsupported reports a Go value that ValueFromAny cannot represent.
	ErrValueUnsupported = errors.New("wire: Go value has no dynamic value form")

	// ErrValueStruct wraps ErrValueUnsupported when a struct needs a handler.
	ErrValueStruct = fmt.Errorf("%w: struct needs WithValueStructHandler", ErrValueUnsupported)

	// ErrValueTooDeep wraps ErrLimitExceeded when lists or maps nest too deeply.
	ErrValueTooDeep = fmt.Errorf("%w: dynamic value nests too deeply", ErrLimitExceeded)

	// ErrValueTooManyNodes wraps ErrLimitExceeded when the node count is too high.
	ErrValueTooManyNodes = fmt.Errorf("%w: dynamic value holds too many values", ErrLimitExceeded)

	// timeType is the reflect type of time.Time.
	timeType = reflect.TypeFor[time.Time]()

	// durationType is the reflect type of time.Duration.
	durationType = reflect.TypeFor[time.Duration]()

	// valueType is the reflect type of Value.
	valueType = reflect.TypeFor[Value]()
)

// ValueOption changes how ValueFromAny and ToAny convert values.
type ValueOption func(*valueOptions)

// valueOptions holds the settings of one conversion.
type valueOptions struct {
	// structHandler supplies a replacement for a struct, or is nil to reject structs.
	structHandler func(reflect.Value) (any, error)

	// maxDepth limits the nesting of lists and maps.
	maxDepth int

	// maxNodes caps the number of converted values.
	maxNodes int

	// textMarshaler stores encoding.TextMarshaler values as their text.
	textMarshaler bool

	// nilAsNull treats nil slices and maps as ValueNull.
	nilAsNull bool

	// uintAsInt stores unsigned integers that fit an int64 as ValueInt.
	uintAsInt bool

	// durationAsInt stores time.Duration as ValueInt nanoseconds.
	durationAsInt bool

	// zeroCopy lets ToAny return strings and byte slices that share memory.
	zeroCopy bool
}

// valueConverter shares one node and depth budget in either direction.
//
// Options are resolved once, before visiting the root.
type valueConverter struct {
	// options holds the resolved settings of the conversion.
	options valueOptions

	// nodes counts the values converted so far.
	nodes int
}

// ToAny converts v and its descendants into plain Go values.
//
// ToAny copies byte slices unless WithValueZeroCopy(true) allows sharing. Times use a
// fixed zone with the stored offset, or UTC for a zero offset.
//
// Takes options (...ValueOption) which control conversion limits and byte sharing.
//
// Returns any which holds nil, bool, int64, uint64, float64, string, []byte, time.Time,
// []any or map[string]any.
// Returns error which reports ErrValueTooDeep, ErrValueTooManyNodes or ErrInvalidValue.
//
//rocq:borrows options claim=P-VALUE-CONVERT
//rocq:ensures self.kind <= ValueBytes ==> result.1 == nil claim=P-VALUE-CONVERT
//rocq:ensures self.kind > ValueTime ==> result.1 != nil claim=P-VALUE-CONVERT
func (v Value) ToAny(options ...ValueOption) (any, error) {
	converter := valueConverter{options: resolveValueOptions(options), nodes: 0}
	return converter.fromValue(v, 0)
}

// ToAny converts a verified frame's dynamic value to the same Go types as Value.ToAny.
//
// A node or entry range outside the table reports ErrBoundsViolation.
// By default, ToAny copies strings, map keys and byte slices. If you pass
// WithValueZeroCopy(true), keep the frame alive and unchanged while using the result.
//
// Takes options (...ValueOption) which control conversion limits and memory sharing.
//
// Returns any which holds the converted Go value, or nil for ValueNull.
// Returns error which reports ErrValueTooDeep, ErrValueTooManyNodes or ErrInvalidValue.
//
//rocq:borrows options claim=P-VALUE-CONVERT
//rocq:ensures self.ref == 0 ==> result.1 == nil claim=P-VALUE-CONVERT
func (v ValueView) ToAny(options ...ValueOption) (any, error) {
	converter := valueConverter{options: resolveValueOptions(options), nodes: 0}
	return converter.fromView(v, 0)
}

// countNode counts the next value against the node limit.
//
// Returns error which wraps ErrValueTooManyNodes if the count exceeds the limit.
//
//rocq:inline callers=(*valueConverter).fromValue,(*valueConverter).fromView,(*valueConverter).convert,(*valueConverter).validateOwnedList,(*valueConverter).validateOwnedMap claim=P-PERF-INLINE
//rocq:allocates 0 via=tooManyValueNodes claim=P-PERF-ZEROALLOC
//rocq:ensures (result == nil) == (old(self.nodes) < self.options.maxNodes) claim=P-VALUE-CONVERT
//rocq:ensures result == nil ==> self.nodes == old(self.nodes) + 1 claim=P-VALUE-CONVERT
//rocq:ensures result != nil ==> self.nodes == old(self.nodes) claim=P-VALUE-CONVERT
func (c *valueConverter) countNode() error {
	if c.nodes >= c.options.maxNodes {
		return tooManyValueNodes(c.options.maxNodes)
	}
	c.nodes++
	return nil
}

// tooManyValueNodes builds the error for a value that exceeds the node limit.
//
// Takes limit (int) which is the active node limit.
//
// Returns error which wraps ErrValueTooManyNodes.
//
//rocq:ensures result != nil claim=P-VALUE-CONVERT
func tooManyValueNodes(limit int) error {
	return fmt.Errorf(valueTooManyNodesFormat, ErrValueTooManyNodes, limit)
}

// tooManyValueLevels builds the error for a value that exceeds the nesting limit.
//
// Takes limit (int) which is the active nesting limit.
//
// Returns error which wraps ErrValueTooDeep.
//
//rocq:ensures result != nil claim=P-VALUE-CONVERT
func tooManyValueLevels(limit int) error {
	return fmt.Errorf("%w: limit %d", ErrValueTooDeep, limit)
}

// unsupportedValueType builds the error for a Go type without a dynamic value form.
//
// Takes value (reflect.Value) which supplies the rejected type.
//
// Returns error which wraps ErrValueUnsupported.
func unsupportedValueType(value reflect.Value) error {
	return fmt.Errorf("%w: %s", ErrValueUnsupported, value.Type())
}

// checkDepth checks whether another list or map can nest at depth.
//
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns error which wraps ErrValueTooDeep when the limit is reached.
//
//rocq:inline callers=(*valueConverter).fromViewList,(*valueConverter).fromViewMap,(*valueConverter).convertList,(*valueConverter).convertMap claim=P-PERF-INLINE
//rocq:allocates 0 via=tooManyValueLevels claim=P-PERF-ZEROALLOC
//rocq:ensures (result != nil) == (depth >= self.options.maxDepth) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes == old(self.nodes) claim=P-VALUE-CONVERT
func (c *valueConverter) checkDepth(depth int) error {
	if depth >= c.options.maxDepth {
		return tooManyValueLevels(c.options.maxDepth)
	}
	return nil
}

// checkChildCount verifies count child nodes fit in the remaining budget before allocating.
//
// Takes count (int) which gives the number of direct children in a list or map.
//
// Returns error which wraps ErrValueTooManyNodes when count exceeds the remaining budget.
//
//rocq:inline callers=(*valueConverter).fromViewList,(*valueConverter).fromViewMap,(*valueConverter).validateOwnedList,(*valueConverter).validateOwnedMap claim=P-PERF-INLINE
//rocq:allocates 0 via=tooManyValueNodes claim=P-PERF-ZEROALLOC
//rocq:ensures (result != nil) == (count > self.options.maxNodes - self.nodes) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes == old(self.nodes) claim=P-VALUE-CONVERT
func (c *valueConverter) checkChildCount(count int) error {
	if count > c.options.maxNodes-c.nodes {
		return tooManyValueNodes(c.options.maxNodes)
	}
	return nil
}

// fromValue converts an owned value and its children to Go values.
//
// Takes value (Value) which supplies the root of the subtree to convert.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns any which holds the converted Go value.
// Returns error which reports a limit violation or an invalid value.
//
//rocq:ensures old(self.nodes) >= self.options.maxNodes ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) && self.nodes <= max(old(self.nodes),self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) fromValue(value Value, depth int) (any, error) {
	if err := c.countNode(); err != nil {
		return nil, err
	}
	switch value.kind {
	case ValueList:
		return c.fromValueList(value.list, depth)
	case ValueMap:
		return c.fromValueMap(value.entries, depth)
	case ValueBytes:
		return c.viewBytes(value.bytes), nil
	case ValueTime:
		instant, ok := value.AsTime()
		if !ok {
			return nil, ErrInvalidValue
		}
		return instant, nil
	default:
		return scalarToAny(value.kind, value.bits, value.text)
	}
}

// fromValueList converts the elements of an owned list.
//
// Takes items ([]Value) which holds the elements.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns any which holds the elements in order as []any.
// Returns error which reports excessive nesting or the first element error.
//
//rocq:codegen boundschecks == 0 claim=P-VALUE-CONVERT
//rocq:ensures depth >= self.options.maxDepth ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
//rocq:ensures result.1 == nil ==> self.nodes - old(self.nodes) >= len(items) claim=P-VALUE-CONVERT
func (c *valueConverter) fromValueList(items []Value, depth int) (any, error) {
	if err := c.checkDepth(depth); err != nil {
		return nil, err
	}
	if err := c.checkChildCount(len(items)); err != nil {
		return nil, err
	}
	result := make([]any, len(items))
	for index := range items {
		item, err := c.fromValue(items[index], depth+1)
		if err != nil {
			return nil, err
		}
		result[index] = item
	}
	return result, nil
}

// fromValueMap converts the entries of an owned map.
//
// Takes entries (map[string]Value) which holds the entries.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns any which holds the converted entries as map[string]any.
// Returns error which reports excessive nesting or a map entry error.
//
//rocq:ensures depth >= self.options.maxDepth ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) fromValueMap(entries map[string]Value, depth int) (any, error) {
	if err := c.checkDepth(depth); err != nil {
		return nil, err
	}
	if err := c.checkChildCount(len(entries)); err != nil {
		return nil, err
	}
	result := make(map[string]any, len(entries))
	for key, entry := range entries {
		item, err := c.fromValue(entry, depth+1)
		if err != nil {
			return nil, err
		}
		result[key] = item
	}
	return result, nil
}

// fromView converts a borrowed value and its children to Go values.
//
// Takes view (ValueView) which borrows the value.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns any which holds the converted Go value.
// Returns error which reports a limit violation, bounds error or an invalid value.
//
//rocq:codegen boundschecks == 0 claim=P-VALUE-CONVERT
//rocq:ensures old(self.nodes) >= self.options.maxNodes ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) && self.nodes <= max(old(self.nodes),self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) fromView(view ValueView, depth int) (any, error) {
	if err := c.countNode(); err != nil {
		return nil, err
	}
	if view.ref == 0 {
		return nil, nil
	}
	node := view.nodeSlice()
	if len(node) != int(ValueNodeStride) {
		return nil, ErrBoundsViolation
	}
	kind := ValueKind(node[0])
	if !kind.Valid() {
		return nil, ErrInvalidValue
	}
	switch kind {
	case ValueList, ValueMap:
		start := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
		count := binary.LittleEndian.Uint32(node[valueSecondWordOffset:])
		if kind == ValueList {
			return c.fromViewList(view.table, start, count, depth)
		}
		return c.fromViewMap(view.table, start, count, depth)
	case ValueString:
		reference := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
		if reference > view.table.StringCount {
			return nil, ErrBoundsViolation
		}
		return c.viewString(view.table.stringBytesAt(reference)), nil
	case ValueBytes:
		reference := binary.LittleEndian.Uint32(node[valuePayloadOffset:])
		if reference > view.table.BlobCount {
			return nil, ErrBoundsViolation
		}
		return c.viewBytes(view.table.blobBytesAt(reference)), nil
	case ValueTime:
		nanos, offset, ok := view.AsTimeParts()
		if !ok {
			return nil, ErrInvalidValue
		}
		return timeFromValueParts(nanos, offset), nil
	default:
		return scalarToAny(kind, binary.LittleEndian.Uint64(node[valuePayloadOffset:]), "")
	}
}

// viewBytes returns raw copied or borrowed according to zeroCopy, using []byte{} for nil.
//
// Takes raw ([]byte) which supplies the byte payload.
//
// Returns []byte which is non-nil and owns a copy unless zeroCopy is enabled.
//
//rocq:inline callers=(*valueConverter).fromView,(*valueConverter).fromValue claim=P-PERF-INLINE
//rocq:ensures result != nil claim=P-VALUE-CONVERT
//rocq:ensures len(result) == len(raw) claim=P-VALUE-CONVERT
//rocq:ensures forall i in [0,len(raw)): result[i] == old(raw[i]) claim=P-VALUE-CONVERT
func (c *valueConverter) viewBytes(raw []byte) []byte {
	if c.options.zeroCopy {
		if raw == nil {
			return []byte{}
		}
		return raw
	}
	return append(make([]byte, 0, len(raw)), raw...)
}

// viewString reads text from the frame.
//
// Takes raw ([]byte) which borrows the UTF-8 bytes.
//
// Returns string which copies raw unless zero-copy mode and the build permit sharing.
//
//rocq:inline callers=(*valueConverter).fromView,(*valueConverter).fromViewMap claim=P-PERF-INLINE
//rocq:ensures len(result) == len(raw) claim=P-VALUE-CONVERT
//rocq:ensures forall i in [0,len(raw)): result[i] == old(raw[i]) claim=P-VALUE-CONVERT
func (c *valueConverter) viewString(raw []byte) string {
	if len(raw) == 0 {
		return ""
	}
	if c.options.zeroCopy {
		return BytesToStringPinned(raw)
	}
	return string(raw)
}

// fromViewList converts the elements of a borrowed list.
//
// Takes table (*ValueTable) which borrows the frame's value tables and slabs.
// Takes start (uint32) which names the first list entry.
// Takes count (uint32) which is the number of entries.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns any which holds the elements in order as []any.
// Returns error which reports excessive nesting, bounds or element conversion failures.
//
//rocq:codegen boundschecks == 0 claim=P-VALUE-CONVERT
//rocq:ensures depth >= self.options.maxDepth ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) fromViewList(table *ValueTable, start, count uint32, depth int) (any, error) {
	if err := c.checkDepth(depth); err != nil {
		return nil, err
	}
	if count == 0 {
		return []any{}, nil
	}
	if !table.validNodeRange(start, count) {
		return nil, ErrBoundsViolation
	}
	if err := c.checkChildCount(int(count)); err != nil {
		return nil, err
	}
	result := make([]any, count)
	for index := range result {
		start++
		item, err := c.fromView(ValueView{table: table, ref: start}, depth+1)
		if err != nil {
			return nil, err
		}
		result[index] = item
	}
	return result, nil
}

// fromViewMap converts the entries of a borrowed map.
//
// Takes table (*ValueTable) which borrows the frame's value tables and slabs.
// Takes start (uint32) which names the first map entry.
// Takes count (uint32) which is the number of entries.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns any which holds the converted entries as map[string]any.
// Returns error which reports excessive nesting, bounds or map entry conversion failures.
//
//rocq:ensures depth >= self.options.maxDepth ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) fromViewMap(table *ValueTable, start, count uint32, depth int) (any, error) {
	if err := c.checkDepth(depth); err != nil {
		return nil, err
	}
	if count == 0 {
		return map[string]any{}, nil
	}
	entries, ok := table.mapEntryRange(start, count)
	if !ok {
		return nil, ErrBoundsViolation
	}
	if err := c.checkChildCount(int(count)); err != nil {
		return nil, err
	}
	result := make(map[string]any, count)
	for len(entries) >= int(ValueMapEntryStride) {
		keyRef := binary.LittleEndian.Uint32(entries)
		if keyRef > table.StringCount {
			return nil, ErrBoundsViolation
		}
		valRef := binary.LittleEndian.Uint32(entries[valueMapValueOffset:])
		entries = entries[ValueMapEntryStride:]
		item, err := c.fromView(NewValueView(table, valRef), depth+1)
		if err != nil {
			return nil, err
		}
		result[c.viewString(table.stringBytesAt(keyRef))] = item
	}
	return result, nil
}

// convert counts and converts one Go value and its descendants.
//
// Takes value (any) which supplies the next node.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the converted node.
// Returns error which reports a conversion failure or a limit violation.
//
//rocq:generator any generateConversionInput inputs=all
//rocq:ensures old(self.nodes) >= self.options.maxNodes ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) && self.nodes <= max(old(self.nodes),self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) convert(value any, depth int) (Value, error) {
	if err := c.countNode(); err != nil {
		return NullValue(), err
	}
	if converted, handled, err := c.convertCommon(value, depth); handled {
		return converted, err
	}
	return c.convertReflected(reflect.ValueOf(value), depth, true)
}

// convertCommonContainer converts common Go slice and map types without reflection.
//
// Takes value (any) which supplies the next node.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the converted list or map.
// Returns bool which is false when the type needs reflection.
// Returns error which reports excessive nesting or the first failing index or key.
func (c *valueConverter) convertCommonContainer(value any, depth int) (Value, bool, error) {
	switch typed := value.(type) {
	case []string:
		if typed == nil {
			converted, err := c.nilContainer(ValueList, depth)
			return converted, true, err
		}
		converted, err := c.convertStringSlice(typed, depth)
		return converted, true, err
	case map[string]string:
		if typed == nil {
			converted, err := c.nilContainer(ValueMap, depth)
			return converted, true, err
		}
		converted, err := c.convertStringToStringMap(typed, depth)
		return converted, true, err
	case map[string]Value:
		if typed == nil {
			converted, err := c.nilContainer(ValueMap, depth)
			return converted, true, err
		}
		converted, err := c.convertStringToValueMap(typed, depth)
		return converted, true, err
	case map[string]any:
		if typed == nil {
			converted, err := c.nilContainer(ValueMap, depth)
			return converted, true, err
		}
		converted, err := c.convertStringMap(typed, depth)
		return converted, true, err
	case []any:
		if typed == nil {
			converted, err := c.nilContainer(ValueList, depth)
			return converted, true, err
		}
		converted, err := c.convertAnySlice(typed, depth)
		return converted, true, err
	default:
		return NullValue(), false, nil
	}
}

// convertCommon converts common Go types without reflection.
//
// Takes value (any) which supplies the next node.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the converted node.
// Returns bool which is false when the type needs reflection.
// Returns error which reports a conversion failure or a limit violation.
//
//rocq:generator any generateConversionInput inputs=all
//rocq:ensures result.2 != nil ==> result.1 && result.0.kind == ValueNull claim=P-VALUE-CONVERT
//rocq:ensures !result.1 ==> result.0.kind == ValueNull && result.2 == nil claim=P-VALUE-CONVERT
func (c *valueConverter) convertCommon(value any, depth int) (Value, bool, error) {
	switch typed := value.(type) {
	case nil:
		return NullValue(), true, nil
	case bool:
		return BoolValue(typed), true, nil
	case string:
		return StringValue(typed), true, nil
	case []byte:
		if typed == nil {
			converted, err := c.nilContainer(ValueBytes, depth)
			return converted, true, err
		}
		return BytesValue(typed), true, nil
	case int:
		return IntValue(int64(typed)), true, nil
	case int64:
		return IntValue(typed), true, nil
	case uint64:
		return c.convertUint(typed), true, nil
	case float32:
		return FloatValue(float64(typed)), true, nil
	case float64:
		return FloatValue(typed), true, nil
	case time.Time:
		converted, err := convertTime(typed)
		return converted, true, err
	case time.Duration:
		if c.options.durationAsInt {
			return IntValue(int64(typed)), true, nil
		}
		return StringValue(typed.String()), true, nil
	case Value:
		return c.validateOwnedValue(typed, depth)
	case *Value:
		if typed == nil {
			return NullValue(), true, nil
		}
		return c.validateOwnedValue(*typed, depth)
	default:
		return c.convertCommonContainer(value, depth)
	}
}

// convertReflected follows pointers and interfaces and converts the underlying value.
//
// Takes value (reflect.Value) which supplies the next node.
// Takes depth (int) which counts the enclosing lists and maps.
// Takes allowHandler (bool) which permits the struct handler to replace this node.
//
// Returns Value which holds the converted node.
// Returns error which reports an unsupported type or a conversion failure.
//
//rocq:ensures result.1 != nil ==> result.0.kind == ValueNull claim=P-VALUE-CONVERT
//rocq:ensures result.1 == nil ==> result.0.kind <= ValueTime claim=P-VALUE-CONVERT
func (c *valueConverter) convertReflected(value reflect.Value, depth int, allowHandler bool) (Value, error) {
	if !value.IsValid() {
		return NullValue(), nil
	}
	for hops := 0; value.Kind() == reflect.Pointer || value.Kind() == reflect.Interface; hops++ {
		if value.IsNil() {
			return NullValue(), nil
		}
		if hops >= maxPointerIndirections {
			return NullValue(), fmt.Errorf("%w: pointer indirection limit %d", ErrValueTooDeep, maxPointerIndirections)
		}
		if value.Kind() == reflect.Pointer {
			if converted, handled, err := c.convertSpecial(value); handled {
				return converted, err
			}
		}
		value = value.Elem()
	}
	if value.Type() == valueType {
		return c.convertReflectedValue(value, depth)
	}
	if converted, handled, err := c.convertSpecial(value); handled {
		return converted, err
	}
	switch value.Kind() {
	case reflect.Bool:
		return BoolValue(value.Bool()), nil
	case reflect.String:
		return StringValue(value.String()), nil
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return IntValue(value.Int()), nil
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return c.convertUint(value.Uint()), nil
	case reflect.Float32, reflect.Float64:
		return FloatValue(value.Float()), nil
	case reflect.Slice, reflect.Array:
		return c.convertList(value, depth)
	case reflect.Map:
		return c.convertMap(value, depth)
	case reflect.Struct:
		return c.convertStruct(value, depth, allowHandler)
	default:
		return NullValue(), unsupportedValueType(value)
	}
}

// convertReflectedValue checks a pre-built Value that was reached through reflection.
//
// Takes value (reflect.Value) which holds a Value.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the same value on success.
// Returns error which reports another type, a limit violation or an invalid value.
func (c *valueConverter) convertReflectedValue(value reflect.Value, depth int) (Value, error) {
	owned, ok := reflect.TypeAssert[Value](value)
	if !ok {
		return NullValue(), unsupportedValueType(value)
	}
	converted, _, err := c.validateOwnedValue(owned, depth)
	return converted, err
}

// convertSpecial handles times, durations and text marshalers before conversion by kind.
//
// Takes value (reflect.Value) which may also point to a time or duration.
//
// Returns Value which holds the converted time, duration or text.
// Returns bool which reports whether a special rule applied.
// Returns error which reports an out-of-range time or a MarshalText failure.
//
//rocq:ensures result.2 != nil ==> result.1 && result.0.kind == ValueNull claim=P-VALUE-CONVERT
//rocq:ensures !result.1 ==> result.0.kind == ValueNull && result.2 == nil claim=P-VALUE-CONVERT
//rocq:ensures result.1 && result.2 == nil ==> result.0.kind == ValueInt || result.0.kind == ValueTime || result.0.kind == ValueString claim=P-VALUE-CONVERT
func (c *valueConverter) convertSpecial(value reflect.Value) (Value, bool, error) {
	if value.Kind() == reflect.Pointer && !value.IsNil() {
		if element := value.Type().Elem(); element == timeType || element == durationType {
			value = value.Elem()
		}
	}
	switch value.Type() {
	case timeType:
		instant, ok := reflect.TypeAssert[time.Time](value)
		if !ok {
			return NullValue(), true, unsupportedValueType(value)
		}
		converted, err := convertTime(instant)
		return converted, true, err
	case durationType:
		if c.options.durationAsInt {
			return IntValue(value.Int()), true, nil
		}
		duration, ok := reflect.TypeAssert[time.Duration](value)
		if !ok {
			return NullValue(), true, unsupportedValueType(value)
		}
		return StringValue(duration.String()), true, nil
	default:
	}
	if !c.options.textMarshaler {
		return NullValue(), false, nil
	}
	marshaler, ok := valueTextMarshaler(value)
	if !ok {
		return NullValue(), false, nil
	}
	text, err := marshaler.MarshalText()
	if err != nil {
		return NullValue(), true, fmt.Errorf("%w: %s text: %w", ErrValueUnsupported, value.Type(), err)
	}
	return StringValue(string(text)), true, nil
}

// convertStruct converts the replacement supplied by the struct handler.
//
// Takes value (reflect.Value) which holds the input struct.
// Takes depth (int) which counts the enclosing lists and maps.
// Takes allowHandler (bool) which prevents a second handler call for the same node when
// false.
//
// Returns Value which holds the converted replacement.
// Returns error which reports ErrValueStruct if no handler can run, a handler error or a
// failure to convert the replacement.
//
//rocq:ensures !allowHandler ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures result.1 != nil ==> result.0.kind == ValueNull claim=P-VALUE-CONVERT
func (c *valueConverter) convertStruct(value reflect.Value, depth int, allowHandler bool) (Value, error) {
	if c.options.structHandler == nil || !allowHandler {
		return NullValue(), fmt.Errorf("%w: %s", ErrValueStruct, value.Type())
	}
	replacement, err := c.options.structHandler(value)
	if err != nil {
		return NullValue(), fmt.Errorf("%w: %s: %w", ErrValueUnsupported, value.Type(), err)
	}
	if converted, handled, err := c.convertCommon(replacement, depth); handled {
		return converted, err
	}
	return c.convertReflected(reflect.ValueOf(replacement), depth, false)
}

// convertStringMap converts a non-nil map[string]any.
//
// Takes value (map[string]any) which supplies the entries to convert.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the converted entries under their original keys.
// Returns error which reports excessive nesting or a map entry error.
//
//rocq:ensures depth >= self.options.maxDepth ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) convertStringMap(value map[string]any, depth int) (Value, error) {
	if err := c.checkDepth(depth); err != nil {
		return NullValue(), err
	}
	if err := c.checkChildCount(len(value)); err != nil {
		return NullValue(), err
	}
	entries := make(map[string]Value, len(value))
	for key, item := range value {
		converted, err := c.convert(item, depth+1)
		if err != nil {
			return NullValue(), fmt.Errorf(valueKeyErrorFormat, key, err)
		}
		entries[key] = converted
	}
	return MapValue(entries), nil
}

// convertAnySlice converts a non-nil []any.
//
// Takes value ([]any) which supplies the elements to convert.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the converted elements in order.
// Returns error which reports excessive nesting or the first failing index.
//
//rocq:codegen boundschecks == 0 claim=P-VALUE-CONVERT
//rocq:ensures depth >= self.options.maxDepth ==> result.1 != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) convertAnySlice(value []any, depth int) (Value, error) {
	if err := c.checkDepth(depth); err != nil {
		return NullValue(), err
	}
	if err := c.checkChildCount(len(value)); err != nil {
		return NullValue(), err
	}
	items := make([]Value, len(value))
	for index, item := range value {
		converted, err := c.convert(item, depth+1)
		if err != nil {
			return NullValue(), fmt.Errorf(valueIndexErrorFormat, index, err)
		}
		items[index] = converted
	}
	return ListValue(items...), nil
}

// convertStringSlice converts a non-nil []string without reflection.
//
// Takes value ([]string) which supplies the elements to convert.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the elements in order as a ValueList.
// Returns error which reports excessive nesting or the first failing index.
func (c *valueConverter) convertStringSlice(value []string, depth int) (Value, error) {
	if err := c.checkDepth(depth); err != nil {
		return NullValue(), err
	}
	if err := c.checkChildCount(len(value)); err != nil {
		return NullValue(), err
	}
	items := make([]Value, len(value))
	for index, item := range value {
		if err := c.countNode(); err != nil {
			return NullValue(), fmt.Errorf(valueIndexErrorFormat, index, err)
		}
		items[index] = StringValue(item)
	}
	return ListValue(items...), nil
}

// convertStringToStringMap converts a non-nil map[string]string without reflection.
//
// Takes value (map[string]string) which supplies the entries to convert.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the entries under their original keys.
// Returns error which reports excessive nesting or a map entry error.
func (c *valueConverter) convertStringToStringMap(value map[string]string, depth int) (Value, error) {
	if err := c.checkDepth(depth); err != nil {
		return NullValue(), err
	}
	if err := c.checkChildCount(len(value)); err != nil {
		return NullValue(), err
	}
	entries := make(map[string]Value, len(value))
	for key, item := range value {
		if err := c.countNode(); err != nil {
			return NullValue(), fmt.Errorf(valueKeyErrorFormat, key, err)
		}
		entries[key] = StringValue(item)
	}
	return MapValue(entries), nil
}

// convertStringToValueMap converts a non-nil map[string]Value without reflection.
//
// Takes value (map[string]Value) which supplies the entries to check and copy.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the entries under their original keys.
// Returns error which reports excessive nesting or a map entry error.
func (c *valueConverter) convertStringToValueMap(value map[string]Value, depth int) (Value, error) {
	if err := c.checkDepth(depth); err != nil {
		return NullValue(), err
	}
	if err := c.checkChildCount(len(value)); err != nil {
		return NullValue(), err
	}
	entries := make(map[string]Value, len(value))
	for key, item := range value {
		if err := c.countNode(); err != nil {
			return NullValue(), fmt.Errorf(valueKeyErrorFormat, key, err)
		}
		converted, _, err := c.validateOwnedValue(item, depth+1)
		if err != nil {
			return NullValue(), fmt.Errorf(valueKeyErrorFormat, key, err)
		}
		entries[key] = converted
	}
	return MapValue(entries), nil
}

// convertList converts a slice or array to ValueList or ValueBytes.
//
// Takes value (reflect.Value) which is the slice or array.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds bytes for uint8 elements, a list for other elements or
// ValueNull for a nil slice by default.
// Returns error which reports excessive nesting or the first failing index.
//
//rocq:generator reflect.Value generateReflectedList inputs=all
//rocq:ensures result.1 != nil ==> result.0.kind == ValueNull claim=P-VALUE-CONVERT
//rocq:ensures result.1 == nil ==> result.0.kind == ValueNull || result.0.kind == ValueBytes || result.0.kind == ValueList claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) && self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
//rocq:codegen boundschecks == 0 claim=P-VALUE-CONVERT
func (c *valueConverter) convertList(value reflect.Value, depth int) (Value, error) {
	isBytes := value.Type().Elem().Kind() == reflect.Uint8
	if value.Kind() == reflect.Slice && value.IsNil() {
		if isBytes {
			return c.nilContainer(ValueBytes, depth)
		}
		return c.nilContainer(ValueList, depth)
	}
	if isBytes {
		return BytesValue(valueByteContents(value)), nil
	}
	if err := c.checkDepth(depth); err != nil {
		return NullValue(), err
	}
	if err := c.checkChildCount(value.Len()); err != nil {
		return NullValue(), err
	}
	items := make([]Value, value.Len())
	for index := range items {
		item := value.Index(index)
		var converted Value
		var err error
		switch item.Kind() {
		case reflect.Interface, reflect.Map, reflect.Struct:
			converted, err = c.convert(item.Interface(), depth+1)
		default:
			if err = c.countNode(); err == nil {
				converted, err = c.convertReflected(item, depth+1, true)
			}
		}
		if err != nil {
			return NullValue(), fmt.Errorf(valueIndexErrorFormat, index, err)
		}
		items[index] = converted
	}
	return ListValue(items...), nil
}

// convertMap converts maps with string or named string keys.
//
// Takes value (reflect.Value) which supplies the map.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds the converted entries or the configured nil map value.
// Returns error which reports a non-string key type, excessive nesting or a failed entry
// conversion.
//
//rocq:generator reflect.Value generateReflectedMap inputs=all
//rocq:ensures result.1 != nil ==> result.0.kind == ValueNull claim=P-VALUE-CONVERT
//rocq:ensures result.1 == nil ==> result.0.kind == ValueNull || result.0.kind == ValueMap claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) && self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) convertMap(value reflect.Value, depth int) (Value, error) {
	if value.Type().Key().Kind() != reflect.String {
		return NullValue(), fmt.Errorf("%w: %s has keys that are not strings", ErrValueUnsupported, value.Type())
	}
	if value.IsNil() {
		return c.nilContainer(ValueMap, depth)
	}
	if err := c.checkDepth(depth); err != nil {
		return NullValue(), err
	}
	if err := c.checkChildCount(value.Len()); err != nil {
		return NullValue(), err
	}
	entries := make(map[string]Value, value.Len())
	iterator := value.MapRange()
	for iterator.Next() {
		key := iterator.Key().String()
		converted, err := c.convert(iterator.Value().Interface(), depth+1)
		if err != nil {
			return NullValue(), fmt.Errorf(valueKeyErrorFormat, key, err)
		}
		entries[key] = converted
	}
	return MapValue(entries), nil
}

// convertUint chooses the integer kind for an unsigned input.
//
// Takes value (uint64) which supplies the unsigned integer.
//
// Returns Value which uses ValueInt if uintAsInt is set and value fits in int64,
// or ValueUint otherwise.
//
//rocq:inline callers=(*valueConverter).convertReflected claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures result.bits == value claim=P-VALUE-CONVERT
//rocq:ensures self.options.uintAsInt && value <= 9223372036854775807 ==> result.kind == ValueInt claim=P-VALUE-CONVERT
//rocq:ensures !self.options.uintAsInt || value > 9223372036854775807 ==> result.kind == ValueUint claim=P-VALUE-CONVERT
func (c *valueConverter) convertUint(value uint64) Value {
	if c.options.uintAsInt && value <= math.MaxInt64 {
		return IntValue(int64(value))
	}
	return UintValue(value)
}

// nilContainer converts a nil slice or map to null or to an empty container.
//
// An empty list or map still counts as a level of nesting. A byte payload does not.
//
// Takes kind (ValueKind) which is the container kind.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which is a null or empty container.
// Returns error which reports an excessive nesting depth.
//
//rocq:ensures self.options.nilAsNull ==> result.0.kind == ValueNull && result.1 == nil claim=P-VALUE-CONVERT
//rocq:ensures !self.options.nilAsNull && kind == ValueBytes ==> result.0.kind == ValueBytes && result.1 == nil claim=P-VALUE-CONVERT
//rocq:ensures !self.options.nilAsNull && kind != ValueBytes ==> (result.1 != nil) == (depth >= self.options.maxDepth) claim=P-VALUE-CONVERT
//rocq:ensures !self.options.nilAsNull && depth < self.options.maxDepth && (kind == ValueMap || kind == ValueList) ==> result.0.kind == kind && result.1 == nil claim=P-VALUE-CONVERT
func (c *valueConverter) nilContainer(kind ValueKind, depth int) (Value, error) {
	if c.options.nilAsNull {
		return NullValue(), nil
	}
	if kind == ValueBytes {
		return BytesValue([]byte{}), nil
	}
	if err := c.checkDepth(depth); err != nil {
		return NullValue(), err
	}
	if kind == ValueMap {
		return MapValue(map[string]Value{}), nil
	}
	return ListValue(), nil
}

// validateOwnedValue checks an already-built Value and its descendants against the
// converter's depth, node and validity rules without copying.
//
// Takes value (Value) which supplies the pre-built dynamic value.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns Value which holds value unchanged on success.
// Returns bool which is always true because Value is handled directly.
// Returns error which reports limit violations or invalid value kinds and time offsets.
//
//rocq:ensures result.1 claim=P-VALUE-CONVERT
//rocq:ensures result.2 == nil ==> result.0.kind == value.kind claim=P-VALUE-CONVERT
//rocq:ensures result.2 != nil ==> result.0.kind == ValueNull claim=P-VALUE-CONVERT
//rocq:ensures value.kind > ValueTime ==> result.2 != nil claim=P-VALUE-CONVERT
func (c *valueConverter) validateOwnedValue(value Value, depth int) (Value, bool, error) {
	switch value.kind {
	case ValueNull, ValueBool, ValueInt, ValueUint, ValueFloat, ValueString, ValueBytes:
		return value, true, nil
	case ValueTime:
		if !validValueTimeOffset(value.offset) {
			return NullValue(), true, fmt.Errorf("%w: invalid time value", ErrValueUnsupported)
		}
		return value, true, nil
	case ValueList:
		if err := c.validateOwnedList(value.list, depth); err != nil {
			return NullValue(), true, err
		}
		return value, true, nil
	case ValueMap:
		if err := c.validateOwnedMap(value.entries, depth); err != nil {
			return NullValue(), true, err
		}
		return value, true, nil
	default:
		return NullValue(), true, ErrInvalidValue
	}
}

// validateOwnedList counts and validates each element of an owned ValueList.
//
// Takes items ([]Value) which supplies the list elements.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns error which reports depth, node count or element validity failures.
//
//rocq:codegen boundschecks == 0 claim=P-VALUE-CONVERT
//rocq:ensures depth >= self.options.maxDepth ==> result != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
//rocq:ensures result == nil ==> self.nodes - old(self.nodes) >= len(items) claim=P-VALUE-CONVERT
func (c *valueConverter) validateOwnedList(items []Value, depth int) error {
	if err := c.checkDepth(depth); err != nil {
		return err
	}
	if err := c.checkChildCount(len(items)); err != nil {
		return err
	}
	for index := range items {
		err := c.countNode()
		if err == nil {
			_, _, err = c.validateOwnedValue(items[index], depth+1)
		}
		if err != nil {
			return fmt.Errorf(valueIndexErrorFormat, index, err)
		}
	}
	return nil
}

// validateOwnedMap counts and validates each entry of an owned ValueMap.
//
// Takes entries (map[string]Value) which supplies the map entries.
// Takes depth (int) which counts the enclosing lists and maps.
//
// Returns error which reports depth, node count or entry validity failures.
//
//rocq:ensures depth >= self.options.maxDepth ==> result != nil claim=P-VALUE-CONVERT
//rocq:ensures self.nodes >= old(self.nodes) claim=P-VALUE-CONVERT
//rocq:ensures self.nodes <= max(old(self.nodes), self.options.maxNodes) claim=P-VALUE-CONVERT
func (c *valueConverter) validateOwnedMap(entries map[string]Value, depth int) error {
	if err := c.checkDepth(depth); err != nil {
		return err
	}
	if err := c.checkChildCount(len(entries)); err != nil {
		return err
	}
	for key, item := range entries {
		err := c.countNode()
		if err == nil {
			_, _, err = c.validateOwnedValue(item, depth+1)
		}
		if err != nil {
			return fmt.Errorf(valueKeyErrorFormat, key, err)
		}
	}
	return nil
}

// ValueFromAny converts a Go value into a dynamic Value.
//
// ValueFromAny follows pointers and interfaces. By default, nil pointers, interfaces,
// slices and string-keyed maps become ValueNull. Nil slices and string-keyed maps
// follow WithValueNilAsNull even if their type also implements encoding.TextMarshaler.
//
// Booleans and strings keep their values. Signed integers and unsigned integers that fit
// in int64 become ValueInt. Larger unsigned integers become ValueUint. Both float types
// become ValueFloat, with float32 widened exactly.
//
// A time.Time outside the range of TimeValue fails with ErrValueUnsupported. Valid times
// keep their zone offsets. Durations become integer nanoseconds. Pre-built Value and
// *Value inputs pass through after validating kinds, time offsets and depth and node
// limits. By default, other encoding.TextMarshaler values become strings. A struct with
// no built-in conversion needs WithValueStructHandler.
//
// Byte slices and byte arrays become ValueBytes. Keep plain []byte inputs unchanged while
// the result uses them. ValueFromAny copies named byte slices and byte arrays. Other
// slices and arrays become lists. Maps need string or named string keys.
//
// By default, lists and maps can nest up to DefaultValueMaxDepth levels. The root and
// its descendants count towards DefaultValueMaxNodes.
//
// Channels, functions, complex numbers and unsafe pointers have no built-in conversion.
// Nested errors identify the failing index or key. Errors from a struct handler or
// MarshalText wrap both ErrValueUnsupported and the original error.
//
// Takes value (any) which supplies the Go value to convert.
// Takes options (...ValueOption) which change conversion rules and limits.
//
// Returns Value which holds the converted data, or ValueNull on error.
// Returns error which reports ErrValueUnsupported, ErrValueStruct, ErrValueTooDeep,
// ErrValueTooManyNodes or ErrInvalidValue.
//
//rocq:generator any generateConversionInput inputs=all
//rocq:borrows options claim=P-VALUE-CONVERT
//rocq:ensures result.1 != nil ==> result.0.kind == ValueNull claim=P-VALUE-CONVERT
//rocq:ensures result.1 == nil ==> result.0.kind <= ValueTime claim=P-VALUE-CONVERT
//rocq:ensures value == nil ==> result.0.kind == ValueNull && result.1 == nil claim=P-VALUE-CONVERT
func ValueFromAny(value any, options ...ValueOption) (Value, error) {
	converter := valueConverter{options: resolveValueOptions(options), nodes: 0}
	return converter.convert(value, 0)
}

// WithValueMaxDepth limits how deeply lists and maps can nest.
//
// The limit starts at DefaultValueMaxDepth. Non-positive settings leave it unchanged.
//
// Takes depth (int) which sets the nesting limit, capped at MaxValueMaxDepth.
//
// Returns ValueOption which applies the depth limit.
//
//rocq:inline claim=P-PERF-INLINE
func WithValueMaxDepth(depth int) ValueOption {
	return func(options *valueOptions) {
		if depth > 0 {
			options.maxDepth = min(depth, MaxValueMaxDepth)
		}
	}
}

// WithValueMaxNodes limits the total number of values in one conversion.
//
// The count includes the root, each list element and each map value. Map keys do not
// count. The limit starts at DefaultValueMaxNodes. Non-positive settings leave it
// unchanged.
//
// Takes count (int) which sets the node limit, capped at MaxValueMaxNodes.
//
// Returns ValueOption which applies the node limit.
//
//rocq:inline claim=P-PERF-INLINE
func WithValueMaxNodes(count int) ValueOption {
	return func(options *valueOptions) {
		if count > 0 {
			options.maxNodes = int(min(uint64(count), MaxValueMaxNodes))
		}
	}
}

// WithValueTextMarshaler controls whether ValueFromAny calls MarshalText.
//
// By default, ValueFromAny uses the text returned by encoding.TextMarshaler. Disabling
// this rule leaves the time.Time and time.Duration conversions unchanged.
//
// Takes enabled (bool) which selects text when true and conversion by kind when false.
//
// Returns ValueOption which sets the text conversion rule.
//
//rocq:inline claim=P-PERF-INLINE
func WithValueTextMarshaler(enabled bool) ValueOption {
	return func(options *valueOptions) {
		options.textMarshaler = enabled
	}
}

// WithValueStructHandler lets ValueFromAny convert otherwise unsupported structs.
//
// The handler can return any supported replacement, such as a map[string]any. If the
// replacement itself needs a struct handler, conversion fails with ErrValueStruct. A nil
// handler rejects structs that need one.
//
// Takes handler (func(reflect.Value) (any, error)) which supplies the replacement.
//
// Returns ValueOption which sets the struct handler.
//
//rocq:inline claim=P-PERF-INLINE
func WithValueStructHandler(handler func(reflect.Value) (any, error)) ValueOption {
	return func(options *valueOptions) {
		options.structHandler = handler
	}
}

// WithValueNilAsNull controls how ValueFromAny converts nil slices and string-keyed maps.
//
// Nil pointers and interfaces always become ValueNull.
//
// Takes enabled (bool) which maps nil containers to ValueNull when true (the default)
// and to empty containers when false.
//
// Returns ValueOption which sets the nil container rule.
//
//rocq:inline claim=P-PERF-INLINE
func WithValueNilAsNull(enabled bool) ValueOption {
	return func(options *valueOptions) {
		options.nilAsNull = enabled
	}
}

// WithValueUintAsInt controls how ValueFromAny stores unsigned integers.
//
// Integers above math.MaxInt64 always become ValueUint.
//
// Takes enabled (bool) which selects ValueInt for inputs that fit in int64 when true
// (the default) and ValueUint for all inputs when false.
//
// Returns ValueOption which sets the unsigned integer rule.
//
//rocq:inline claim=P-PERF-INLINE
func WithValueUintAsInt(enabled bool) ValueOption {
	return func(options *valueOptions) {
		options.uintAsInt = enabled
	}
}

// WithValueDurationAsInt controls how ValueFromAny stores time.Duration values.
//
// Takes enabled (bool) which selects integer nanoseconds by default or the text from
// time.Duration.String when false.
//
// Returns ValueOption which sets the duration rule.
//
//rocq:inline claim=P-PERF-INLINE
func WithValueDurationAsInt(enabled bool) ValueOption {
	return func(options *valueOptions) {
		options.durationAsInt = enabled
	}
}

// WithValueZeroCopy lets ToAny borrow byte slices from a Value or ValueView.
//
// ValueView.ToAny also borrows strings and map keys unless the safe build tag is set.
// Keep the source alive and unchanged for as long as any borrowed data is in use.
//
// Takes enabled (bool) which enables sharing when true and defaults to false.
//
// Returns ValueOption which controls whether ToAny may share storage.
//
//rocq:inline claim=P-PERF-INLINE
func WithValueZeroCopy(enabled bool) ValueOption {
	return func(options *valueOptions) {
		options.zeroCopy = enabled
	}
}

// resolveValueOptions applies non-nil options in order.
//
// Takes options ([]ValueOption) which override the conversion defaults.
//
// Returns valueOptions which holds the settings.
//
//rocq:ensures result.maxDepth > 0 && result.maxDepth <= MaxValueMaxDepth claim=P-VALUE-CONVERT
//rocq:ensures result.maxNodes > 0 && result.maxNodes <= MaxValueMaxNodes claim=P-VALUE-CONVERT
func resolveValueOptions(options []ValueOption) valueOptions {
	if len(options) == 0 {
		return defaultValueOptions()
	}
	resolved := defaultValueOptions()
	for _, option := range options {
		if option != nil {
			option(&resolved)
		}
	}
	return resolved
}

// defaultValueOptions returns the settings of a conversion without options.
//
// Returns valueOptions which holds the default limits and conversion rules.
//
//rocq:inline callers=resolveValueOptions claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:ensures result.maxDepth == DefaultValueMaxDepth && result.maxNodes == DefaultValueMaxNodes claim=P-VALUE-CONVERT
//rocq:ensures result.textMarshaler && result.nilAsNull && result.uintAsInt && result.durationAsInt && !result.zeroCopy claim=P-VALUE-CONVERT
func defaultValueOptions() valueOptions {
	return valueOptions{
		structHandler: nil,
		maxDepth:      DefaultValueMaxDepth,
		maxNodes:      DefaultValueMaxNodes,
		textMarshaler: true,
		nilAsNull:     true,
		uintAsInt:     true,
		durationAsInt: true,
		zeroCopy:      false,
	}
}

// convertTime checks that a time and its zone offset fit in a ValueTime.
//
// Takes value (time.Time) which supplies the instant and offset.
//
// Returns Value which holds the time, or ValueNull on error.
// Returns error which wraps ErrValueUnsupported if either component is out of range.
//
//rocq:ensures result.1 == nil ==> result.0.kind == ValueTime && result.0.offset >= -MaxValueTimeOffset && result.0.offset <= MaxValueTimeOffset claim=P-VALUE-CONVERT
//rocq:ensures result.1 != nil ==> result.0.kind == ValueNull claim=P-VALUE-CONVERT
func convertTime(value time.Time) (Value, error) {
	converted := TimeValue(value)
	if !validValueTimeOffset(converted.offset) {
		return NullValue(), fmt.Errorf("%w: time %s is outside the years 1678 to 2262 or its offset is too large", ErrValueUnsupported, value)
	}
	return converted, nil
}

// scalarToAny returns the Go value of a scalar kind.
//
// Takes kind (ValueKind) which selects the scalar type.
// Takes bits (uint64) which holds the payload bits.
// Takes text (string) which holds the text of an owned ValueString.
//
// Returns any which holds the converted Go value.
// Returns error which is ErrInvalidValue for an unknown kind.
//
//rocq:inline callers=(*valueConverter).fromValue,(*valueConverter).fromView claim=P-PERF-INLINE
//rocq:ensures (result.1 == nil) == (kind <= ValueString) claim=P-VALUE-CONVERT
//rocq:ensures kind == ValueNull ==> result.0 == nil claim=P-VALUE-CONVERT
func scalarToAny(kind ValueKind, bits uint64, text string) (any, error) {
	switch kind {
	case ValueNull:
		return nil, nil
	case ValueBool:
		return bits != 0, nil
	case ValueInt:
		//nolint:gosec // The cast preserves the two's complement bits.
		return int64(bits), nil
	case ValueUint:
		return bits, nil
	case ValueFloat:
		return math.Float64frombits(bits), nil
	case ValueString:
		return text, nil
	default:
		return nil, ErrInvalidValue
	}
}

// valueTextMarshaler checks whether ValueFromAny can call MarshalText on value.
//
// Takes value (reflect.Value) which supplies the candidate.
//
// Returns encoding.TextMarshaler which provides the text, or nil if unavailable.
// Returns bool which is false for nil pointers, inaccessible values and types without the
// method.
func valueTextMarshaler(value reflect.Value) (encoding.TextMarshaler, bool) {
	if !value.IsValid() || !value.CanInterface() {
		return nil, false
	}
	container := value
	if value.Kind() == reflect.Pointer {
		container = value.Elem()
	}
	if !container.IsValid() || container.Kind() == reflect.Slice && container.IsNil() {
		return nil, false
	}
	if container.Kind() == reflect.Map && container.IsNil() && container.Type().Key().Kind() == reflect.String {
		return nil, false
	}
	return reflect.TypeAssert[encoding.TextMarshaler](value)
}

// valueByteContents reads a byte slice or array.
//
// Takes value (reflect.Value) which holds a slice or array with element kind uint8.
//
// Returns []byte which shares a plain []byte input and copies all other inputs.
//
//rocq:codegen boundschecks == 0 claim=P-VALUE-CONVERT
func valueByteContents(value reflect.Value) []byte {
	if value.Kind() == reflect.Slice {
		if value.Type() == reflect.TypeFor[[]byte]() {
			return value.Bytes()
		}
		return bytes.Clone(value.Bytes())
	}
	contents := make([]byte, value.Len())
	if value.Type().Elem() == reflect.TypeFor[byte]() {
		reflect.Copy(reflect.ValueOf(contents), value)
		return contents
	}
	for index := range contents {
		contents[index] = byte(value.Index(index).Uint() & math.MaxUint8)
	}
	return contents
}
