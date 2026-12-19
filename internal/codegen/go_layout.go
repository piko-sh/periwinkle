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

package codegen

import (
	"cmp"
	"reflect"
	"slices"

	"piko.sh/periwinkle/wire"
)

const (
	// layoutWordBytes gives the pointer and word width of a 64-bit target.
	layoutWordBytes = 8

	// layoutInterfaceBytes gives the width of an interface value on a 64-bit target.
	layoutInterfaceBytes = 16

	// layoutStringBytes gives the width of a string header on a 64-bit target.
	layoutStringBytes = 16

	// layoutSliceBytes gives the width of a slice header on a 64-bit target.
	layoutSliceBytes = 24

	// layoutHalfWordBytes gives the width of 32-bit scalars.
	layoutHalfWordBytes = 4

	// layoutQuarterWordBytes gives the width of 16-bit scalars.
	layoutQuarterWordBytes = 2
)

// goTypeLayout describes how a Go type is laid out in memory on a 64-bit target.
type goTypeLayout struct {
	// size gives the type width in bytes.
	size int

	// alignment gives the type alignment in bytes.
	alignment int

	// pointerBytes counts the leading bytes up to and including the last pointer word, or
	// zero for a pointer-free type.
	pointerBytes int
}

var (
	// valueDTOLayout holds the 64-bit layout of wire.Value, read from its fields so it
	// follows any change to the type.
	valueDTOLayout = layoutOf64(reflect.TypeFor[wire.Value]())
)

// layoutOf64 computes the 64-bit layout of goType from its kind and fields.
//
// Generated field order must not depend on the machine that runs the generator, so the
// sizes come from fixed 64-bit rules and not from reflect.Type.Size.
//
// Takes goType (reflect.Type) which is the type to measure.
//
// Returns goTypeLayout which holds the size, alignment and pointer prefix.
func layoutOf64(goType reflect.Type) goTypeLayout {
	switch goType.Kind() {
	case reflect.Bool, reflect.Int8, reflect.Uint8:
		return goTypeLayout{size: 1, alignment: 1, pointerBytes: 0}
	case reflect.Int16, reflect.Uint16:
		return goTypeLayout{size: layoutQuarterWordBytes, alignment: layoutQuarterWordBytes, pointerBytes: 0}
	case reflect.Int32, reflect.Uint32, reflect.Float32:
		return goTypeLayout{size: layoutHalfWordBytes, alignment: layoutHalfWordBytes, pointerBytes: 0}
	case reflect.Complex64:
		return goTypeLayout{size: layoutWordBytes, alignment: layoutHalfWordBytes, pointerBytes: 0}
	case reflect.Int, reflect.Uint, reflect.Int64, reflect.Uint64, reflect.Uintptr, reflect.Float64:
		return goTypeLayout{size: layoutWordBytes, alignment: layoutWordBytes, pointerBytes: 0}
	case reflect.Complex128:
		return goTypeLayout{size: layoutStringBytes, alignment: layoutWordBytes, pointerBytes: 0}
	case reflect.Pointer, reflect.Map, reflect.Chan, reflect.Func, reflect.UnsafePointer:
		return goTypeLayout{size: layoutWordBytes, alignment: layoutWordBytes, pointerBytes: layoutWordBytes}
	case reflect.String:
		return goTypeLayout{size: layoutStringBytes, alignment: layoutWordBytes, pointerBytes: layoutWordBytes}
	case reflect.Slice:
		return goTypeLayout{size: layoutSliceBytes, alignment: layoutWordBytes, pointerBytes: layoutWordBytes}
	case reflect.Interface:
		return goTypeLayout{size: layoutInterfaceBytes, alignment: layoutWordBytes, pointerBytes: layoutInterfaceBytes}
	case reflect.Array:
		return arrayLayoutOf64(goType)
	case reflect.Struct:
		return structLayoutOf64(goType)
	case reflect.Invalid:
	}
	return goTypeLayout{size: 0, alignment: 1, pointerBytes: 0}
}

// arrayLayoutOf64 computes the 64-bit layout of an array type.
//
// Takes goType (reflect.Type) which is an array type.
//
// Returns goTypeLayout which holds the size, alignment and pointer prefix.
func arrayLayoutOf64(goType reflect.Type) goTypeLayout {
	element := layoutOf64(goType.Elem())
	length := goType.Len()
	layout := goTypeLayout{size: element.size * length, alignment: element.alignment, pointerBytes: 0}
	if length > 0 && element.pointerBytes > 0 {
		layout.pointerBytes = (length-1)*element.size + element.pointerBytes
	}
	return layout
}

// structLayoutOf64 computes the 64-bit layout of a struct type from its fields.
//
// Takes goType (reflect.Type) which is a struct type.
//
// Returns goTypeLayout which holds the size, alignment and pointer prefix.
func structLayoutOf64(goType reflect.Type) goTypeLayout {
	layout := goTypeLayout{size: 0, alignment: 1, pointerBytes: 0}
	for structField := range goType.Fields() {
		field := layoutOf64(structField.Type)
		offset := alignInteger(layout.size, field.alignment)
		if field.pointerBytes > 0 {
			layout.pointerBytes = offset + field.pointerBytes
		}
		layout.size = offset + field.size
		layout.alignment = max(layout.alignment, field.alignment)
	}
	layout.size = alignInteger(layout.size, layout.alignment)
	return layout
}

// sortGoFieldSpecifications orders struct fields for optimal Go fieldalignment (minimal
// ptrdata).
//
// Takes specifications ([]goFieldSpecification) which contains the fields to reorder in
// place.
func sortGoFieldSpecifications(specifications []goFieldSpecification) {
	slices.SortStableFunc(specifications, func(left, right goFieldSpecification) int {
		leftHasPointer := left.pointerBytes > 0
		rightHasPointer := right.pointerBytes > 0
		if leftHasPointer != rightHasPointer {
			if leftHasPointer {
				return -1
			}
			return 1
		}
		if leftHasPointer {
			leftTail := left.size - left.pointerBytes
			rightTail := right.size - right.pointerBytes
			if diff := cmp.Compare(leftTail, rightTail); diff != 0 {
				return diff
			}
		}
		if diff := cmp.Compare(right.alignment, left.alignment); diff != 0 {
			return diff
		}
		if diff := cmp.Compare(right.size, left.size); diff != 0 {
			return diff
		}
		return cmp.Compare(left.declarationIndex, right.declarationIndex)
	})
}

// alignInteger rounds a size up to a power-of-two alignment. An alignment of one or less
// leaves the size unchanged.
//
// Takes value (int) which gives the size before rounding.
// Takes alignment (int) which gives the required alignment in bytes.
//
// Returns int which gives the aligned size.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-CODEGEN-DET
//rocq:ensures alignment <= 1 ==> result == value claim=P-CODEGEN-DET
//rocq:ensures (alignment > 1 && (alignment & (alignment - 1)) == 0 && value >= 0 && value <= 1048576 && alignment <= 1048576) ==> result >= value && result < value + alignment claim=P-CODEGEN-DET
//rocq:ensures (alignment > 1 && (alignment & (alignment - 1)) == 0 && value >= 0 && value <= 1048576 && alignment <= 1048576) ==> (result & (alignment - 1)) == 0 claim=P-CODEGEN-DET
func alignInteger(value, alignment int) int {
	if alignment <= 1 {
		return value
	}
	mask := alignment - 1
	return (value + mask) &^ mask
}
