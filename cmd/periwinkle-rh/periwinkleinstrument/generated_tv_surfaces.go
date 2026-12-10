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

package periwinkleinstrument

import (
	"cmp"
	"go/ast"
	"go/token"
	"slices"
	"strings"
)

// extractSurfaces extracts cross-surface field access tuples from all surfaces.
func (e *tvASTExtractor) extractSurfaces() {
	e.extractJSONSurfaces()
	for _, file := range e.files {
		e.extractFileMethodSurfaces(file)
	}
	slices.SortFunc(e.surfaces, compareSurfaceAccess)
}

// extractJSONSurfaces emits SurfJSON tuples from pwkJSONSchema.
func (e *tvASTExtractor) extractJSONSurfaces() {
	schema := e.tables.jsonSchema
	if schema == nil {
		return
	}
	for recordIndex := range schema.records {
		record := &schema.records[recordIndex]
		recordName, ok := e.slotToRecord[record.slot]
		if !ok {
			continue
		}
		for fieldIndex := range record.fields {
			field := &record.fields[fieldIndex]
			width := jsonTypeWireWidth(schema, &field.fieldType)
			if width <= 0 {
				continue
			}
			e.surfaces = append(e.surfaces, tvSurfaceAccess{
				record:        recordName,
				field:         field.name,
				surface:       tvSurfaceJSON,
				offset:        field.offset,
				width:         width,
				epochEnd:      field.epochEnd,
				bitmaskOffset: field.bitmaskOffset,
				bitmaskBit:    field.bitmaskBit,
				hasBitmask:    field.hasBitmask,
			})
		}
	}
}

// extractFileMethodSurfaces extracts View, PartialView and Encode field accesses.
//
// Takes file (*ast.File) which supplies generated Go function declarations.
func (e *tvASTExtractor) extractFileMethodSurfaces(file *ast.File) {
	bitmaskByMethod := e.collectHasBitmaskMethods(file)
	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok || function.Body == nil || function.Recv == nil || len(function.Recv.List) == 0 {
			continue
		}
		receiverType := tvReceiverTypeName(function.Recv.List[0].Type)
		switch {
		case strings.HasPrefix(function.Name.Name, tvPrefixWriteRecord):
			e.extractEncodeMethodSurfaces(function)
		case strings.HasSuffix(receiverType, "PartialView"):
			recordName := strings.TrimSuffix(receiverType, "PartialView")
			if e.recordNames[recordName] {
				e.extractViewMethodSurface(recordName, tvSurfacePartialView, function, bitmaskByMethod)
			}
		case strings.HasSuffix(receiverType, "View"):
			recordName := strings.TrimSuffix(receiverType, "View")
			if e.recordNames[recordName] {
				e.extractViewMethodSurface(recordName, tvSurfaceView, function, bitmaskByMethod)
			}
		}
	}
}

// collectHasBitmaskMethods indexes Has<Field>() bitmask checks by receiver+field.
//
// Takes file (*ast.File) which supplies generated Go methods.
//
// Returns map[string]tvBitmaskCheck which maps "<Receiver>.<Field>" to bitmask info.
func (e *tvASTExtractor) collectHasBitmaskMethods(file *ast.File) map[string]tvBitmaskCheck {
	checks := make(map[string]tvBitmaskCheck)
	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok || function.Body == nil || function.Recv == nil || len(function.Recv.List) == 0 {
			continue
		}
		fieldName, hasPrefix := strings.CutPrefix(function.Name.Name, "Has")
		if !hasPrefix || fieldName == "" {
			continue
		}
		receiverType := tvReceiverTypeName(function.Recv.List[0].Type)
		window := e.findExtensionWindow(function.Body)
		check := e.findBitmaskCheck(function.Body, window)
		if check.found {
			checks[receiverType+"."+fieldName] = check
		}
	}
	return checks
}

// extractViewMethodSurface extracts one View or PartialView field access tuple.
//
// Takes recordName (string) which names the schema record.
// Takes surface (string) which identifies SurfView or SurfPartialView.
// Takes function (*ast.FuncDecl) which holds the generated getter method.
// Takes hasChecks (map[string]tvBitmaskCheck) which supplies Has<Field> bitmasks.
func (e *tvASTExtractor) extractViewMethodSurface(
	recordName string,
	surface string,
	function *ast.FuncDecl,
	hasChecks map[string]tvBitmaskCheck,
) {
	fieldName, kind := classifyGetterMethod(function, surface)
	if fieldName == "" {
		return
	}
	window := e.findExtensionWindow(function.Body)
	read := e.findFieldRead(function.Body, window, kind)
	if !read.found {
		return
	}
	check := e.findBitmaskCheck(function.Body, window)
	if !check.found {
		receiverType := tvReceiverTypeName(function.Recv.List[0].Type)
		if indexed, ok := hasChecks[receiverType+"."+fieldName]; ok {
			check = indexed
		}
	}
	epochEnd := int64(0)
	if window.found {
		epochEnd = window.end
	}
	e.surfaces = append(e.surfaces, tvSurfaceAccess{
		record:        recordName,
		field:         fieldName,
		surface:       surface,
		offset:        read.offset,
		width:         read.width,
		epochEnd:      epochEnd,
		bitmaskOffset: check.offset,
		bitmaskBit:    check.bit,
		hasBitmask:    check.found,
	})
}

// findExtensionWindow inspects a getter body for an epoch extension slice binding.
//
// Takes body (*ast.BlockStmt) which holds the method body.
//
// Returns tvExtensionWindow which records the extension start and end offsets.
func (e *tvASTExtractor) findExtensionWindow(body *ast.BlockStmt) tvExtensionWindow {
	var found tvExtensionWindow
	ast.Inspect(body, func(node ast.Node) bool {
		if found.found {
			return false
		}
		assign, ok := node.(*ast.AssignStmt)
		if !ok || len(assign.Lhs) != 1 || len(assign.Rhs) != 1 {
			return true
		}
		ident, ok := assign.Lhs[0].(*ast.Ident)
		if !ok || ident.Name != "extension" {
			return true
		}
		window := e.extractExtensionBounds(assign.Rhs[0])
		if window.found {
			found = window
			return false
		}
		return true
	})
	return found
}

// extractExtensionBounds extracts start and end from (*[N]byte)(v.buffer[base+s :
// base+e]).
//
// Takes expression (ast.Expr) which holds the extension RHS expression.
//
// Returns tvExtensionWindow which records the parsed start and end offsets.
func (e *tvASTExtractor) extractExtensionBounds(expression ast.Expr) tvExtensionWindow {
	var window tvExtensionWindow
	ast.Inspect(expression, func(node ast.Node) bool {
		if window.found {
			return false
		}
		sliceExpr, ok := node.(*ast.SliceExpr)
		if !ok || sliceExpr.Low == nil || sliceExpr.High == nil {
			return true
		}
		start, startOK := e.extractTrailingAddend(sliceExpr.Low)
		end, endOK := e.extractTrailingAddend(sliceExpr.High)
		if startOK && endOK && start < end {
			window = tvExtensionWindow{start: start, end: end, found: true}
			return false
		}
		return true
	})
	return window
}

// extractTrailingAddend returns the constant right addend of base + offset.
//
// Takes expression (ast.Expr) which holds an index expression.
//
// Returns int64 which holds the addend constant.
// Returns bool which reports whether the pattern matched.
func (e *tvASTExtractor) extractTrailingAddend(expression ast.Expr) (int64, bool) {
	binary, ok := expression.(*ast.BinaryExpr)
	if !ok || binary.Op != token.ADD {
		return 0, false
	}
	return e.evalInt(binary.Y)
}

// findBitmaskCheck scans a method body for a presence-bitmask bit test.
//
// Takes body (*ast.BlockStmt) which holds the getter body.
// Takes window (tvExtensionWindow) which supplies any epoch extension base offset.
//
// Returns tvBitmaskCheck which contains the absolute bitmask offset and bit index.
func (e *tvASTExtractor) findBitmaskCheck(
	body *ast.BlockStmt,
	window tvExtensionWindow,
) tvBitmaskCheck {
	var found tvBitmaskCheck
	ast.Inspect(body, func(node ast.Node) bool {
		if found.found {
			return false
		}
		binary, ok := node.(*ast.BinaryExpr)
		if !ok || binary.Op != token.AND {
			return true
		}
		bit, bitOK := e.matchShiftOne(binary.Y)
		if !bitOK {
			return true
		}
		read := e.matchBufferRead(binary.X, window)
		if !read.found {
			return true
		}
		found = tvBitmaskCheck{offset: read.offset, bit: bit, found: true}
		return false
	})
	return found
}

// matchShiftOne matches (uint64(1) << bit) and returns bit.
//
// Takes expression (ast.Expr) which holds the mask shift expression.
//
// Returns int64 which holds the bit position.
// Returns bool which reports whether the expression matched.
func (e *tvASTExtractor) matchShiftOne(expression ast.Expr) (int64, bool) {
	unwrapped := unwrapParens(expression)
	binary, ok := unwrapped.(*ast.BinaryExpr)
	if !ok || binary.Op != token.SHL {
		return 0, false
	}
	left, leftOK := e.evalInt(binary.X)
	right, rightOK := e.evalInt(binary.Y)
	if !leftOK || !rightOK || left != 1 || right < 0 || right >= int64(maxConstantShift) {
		return 0, false
	}
	return right, true
}

// findFieldRead locates the primary wire field read in a getter body.
//
// Takes body (*ast.BlockStmt) which holds the getter statements.
// Takes window (tvExtensionWindow) which supplies any epoch extension base offset.
// Takes kind (string) which classifies normal, slice-len or slice-range getters.
//
// Returns tvOffsetRead which contains the absolute byte offset and width.
func (e *tvASTExtractor) findFieldRead(
	body *ast.BlockStmt,
	window tvExtensionWindow,
	kind string,
) tvOffsetRead {
	for _, statement := range slices.Backward(body.List) {
		read := e.findReadInNode(statement, window, kind)
		if read.found {
			return read
		}
	}
	return tvOffsetRead{offset: 0, width: 0, found: false}
}

// findReadInNode searches a statement for a field read while ignoring bitmask tests.
//
// Takes node (ast.Node) which holds the statement to inspect.
// Takes window (tvExtensionWindow) which supplies any epoch extension base offset.
// Takes kind (string) which classifies the getter pattern.
//
// Returns tvOffsetRead which contains the matched offset and width.
func (e *tvASTExtractor) findReadInNode(
	node ast.Node,
	window tvExtensionWindow,
	kind string,
) tvOffsetRead {
	if kind == tvGetterKindNormal {
		if unionRead := e.findUnionReadInNode(node, window); unionRead.found {
			return unionRead
		}
	}
	var found tvOffsetRead
	ast.Inspect(node, func(inner ast.Node) bool {
		if found.found {
			return false
		}
		if binary, ok := inner.(*ast.BinaryExpr); ok && binary.Op == token.AND {
			if _, isMask := e.matchShiftOne(binary.Y); isMask {
				return false
			}
		}
		read := e.matchDirectRead(inner, window, kind)
		if read.found {
			found = read
			return false
		}
		return true
	})
	return found
}

// findUnionReadInNode matches union getters reading tag at off and payload at off+4.
//
// Takes node (ast.Node) which holds the return statement.
// Takes window (tvExtensionWindow) which supplies any epoch extension base offset.
//
// Returns tvOffsetRead which reports offset off and width 8.
func (e *tvASTExtractor) findUnionReadInNode(
	node ast.Node,
	window tvExtensionWindow,
) tvOffsetRead {
	var (
		tagRead     tvOffsetRead
		payloadRead tvOffsetRead
	)
	ast.Inspect(node, func(inner ast.Node) bool {
		key, value, ok := keyedField(inner)
		if !ok {
			return true
		}
		if key == "tag" {
			tagRead = e.matchBufferRead(value, window)
		}
		if key == "payload" {
			payloadRead = e.matchBufferRead(value, window)
		}
		return true
	})
	if tagRead.found && payloadRead.found && payloadRead.offset == tagRead.offset+tvWidthUint32 {
		return tvOffsetRead{offset: tagRead.offset, width: tvWidthUint64, found: true}
	}
	return tvOffsetRead{offset: 0, width: 0, found: false}
}

// matchDirectRead matches one AST node representing a raw/extension field read.
//
// Takes node (ast.Node) which is the AST expression to check.
// Takes window (tvExtensionWindow) which supplies any epoch extension base offset.
// Takes kind (string) which classifies normal, slice-len or slice-range getters.
//
// Returns tvOffsetRead which reports the matched offset and width.
func (e *tvASTExtractor) matchDirectRead(
	node ast.Node,
	window tvExtensionWindow,
	kind string,
) tvOffsetRead {
	switch kind {
	case tvGetterKindSliceLen:
		read := e.matchEndianRead(node, window)
		if read.found && read.width == tvWidthUint32 && read.offset >= tvWidthUint32 {
			return tvOffsetRead{offset: read.offset - tvWidthUint32, width: tvWidthUint64, found: true}
		}
		return tvOffsetRead{offset: 0, width: 0, found: false}
	case tvGetterKindSliceRange:
		sliceExpr, ok := node.(*ast.SliceExpr)
		if !ok {
			return tvOffsetRead{offset: 0, width: 0, found: false}
		}
		return e.matchSliceExprRead(sliceExpr, window)
	default:
		if read := e.matchEndianRead(node, window); read.found {
			return read
		}
		if sliceExpr, ok := node.(*ast.SliceExpr); ok {
			return e.matchSliceExprRead(sliceExpr, window)
		}
		if indexExpr, ok := node.(*ast.IndexExpr); ok {
			return e.matchIndexExprRead(indexExpr, window)
		}
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
}

// matchBufferRead searches an expression for a raw/extension read.
//
// Takes expression (ast.Expr) which holds the expression to inspect.
// Takes window (tvExtensionWindow) which supplies any epoch extension base offset.
//
// Returns tvOffsetRead which reports the matched offset and width.
func (e *tvASTExtractor) matchBufferRead(
	expression ast.Expr,
	window tvExtensionWindow,
) tvOffsetRead {
	var found tvOffsetRead
	ast.Inspect(expression, func(node ast.Node) bool {
		if found.found {
			return false
		}
		if read := e.matchEndianRead(node, window); read.found {
			found = read
			return false
		}
		if indexExpr, ok := node.(*ast.IndexExpr); ok {
			if read := e.matchIndexExprRead(indexExpr, window); read.found {
				found = read
				return false
			}
		}
		return true
	})
	return found
}

// matchEndianRead matches binary.LittleEndian.Uint{16,32,64}(raw[off:...]).
//
// Takes node (ast.Node) which may be a call to encoding/binary.
// Takes window (tvExtensionWindow) which supplies any epoch extension base offset.
//
// Returns tvOffsetRead which reports the matched offset and width.
func (e *tvASTExtractor) matchEndianRead(
	node ast.Node,
	window tvExtensionWindow,
) tvOffsetRead {
	call, ok := node.(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	width := littleEndianReadWidth(call.Fun)
	if width == 0 {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	sliceExpr, ok := call.Args[0].(*ast.SliceExpr)
	if !ok {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	baseOffset, isTarget := matchRawOrExtension(sliceExpr.X, window)
	if !isTarget {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	low, ok := e.evalSliceLow(sliceExpr.Low)
	if !ok {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	return tvOffsetRead{offset: baseOffset + low, width: width, found: true}
}

// matchSliceExprRead matches raw[lo:hi] with a constant byte width.
//
// Takes sliceExpr (*ast.SliceExpr) which holds the slice expression.
// Takes window (tvExtensionWindow) which supplies any epoch extension base offset.
//
// Returns tvOffsetRead which reports the matched offset and byte span width.
func (e *tvASTExtractor) matchSliceExprRead(
	sliceExpr *ast.SliceExpr,
	window tvExtensionWindow,
) tvOffsetRead {
	if sliceExpr.High == nil {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	baseOffset, isTarget := matchRawOrExtension(sliceExpr.X, window)
	if !isTarget {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	low, lowOK := e.evalSliceLow(sliceExpr.Low)
	high, highOK := e.evalInt(sliceExpr.High)
	if !lowOK || !highOK || high <= low {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	return tvOffsetRead{offset: baseOffset + low, width: high - low, found: true}
}

// matchIndexExprRead matches single-byte reads raw[off] or extension[off].
//
// Takes indexExpr (*ast.IndexExpr) which holds the index expression.
// Takes window (tvExtensionWindow) which supplies any epoch extension base offset.
//
// Returns tvOffsetRead which reports offset and width 1.
func (e *tvASTExtractor) matchIndexExprRead(
	indexExpr *ast.IndexExpr,
	window tvExtensionWindow,
) tvOffsetRead {
	baseOffset, isTarget := matchRawOrExtension(indexExpr.X, window)
	if !isTarget {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	index, ok := e.evalInt(indexExpr.Index)
	if !ok {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	return tvOffsetRead{offset: baseOffset + index, width: tvWidthByte, found: true}
}

// evalSliceLow returns 0 when low is nil, or evaluates low to int64.
//
// Takes low (ast.Expr) which is the lower bound of a slice expression.
//
// Returns int64 which holds the lower bound offset.
// Returns bool which reports whether evaluation succeeded.
func (e *tvASTExtractor) evalSliceLow(low ast.Expr) (int64, bool) {
	if low == nil {
		return 0, true
	}
	return e.evalInt(low)
}

// extractEncodeMethodSurfaces extracts SurfEncode field accesses from pwkWriteRecord_*.
//
// Takes function (*ast.FuncDecl) which holds one generated record writer method.
func (e *tvASTExtractor) extractEncodeMethodSurfaces(function *ast.FuncDecl) {
	recordName := strings.TrimPrefix(function.Name.Name, tvPrefixWriteRecord)
	if !e.recordNames[recordName] || function.Body == nil {
		return
	}
	bitmaskOffsets := e.collectEncodeBitmaskOffsets(function.Body)
	e.extractEncodeStatements(recordName, function.Body.List, bitmaskOffsets)
}

// extractEncodeStatements walks writer statements, descending into record loops.
//
// Takes recordName (string) which names the schema record.
// Takes statements ([]ast.Stmt) which lists statements to inspect.
// Takes bitmaskOffsets (map[string]int64) which maps presenceMaskEpochN to offsets.
func (e *tvASTExtractor) extractEncodeStatements(
	recordName string,
	statements []ast.Stmt,
	bitmaskOffsets map[string]int64,
) {
	for _, statement := range statements {
		switch typed := statement.(type) {
		case *ast.RangeStmt:
			if typed.Body != nil {
				e.extractEncodeStatements(recordName, typed.Body.List, bitmaskOffsets)
			}
		case *ast.ForStmt:
			if typed.Body != nil {
				e.extractEncodeStatements(recordName, typed.Body.List, bitmaskOffsets)
			}
		case *ast.BlockStmt:
			e.extractEncodeStatements(recordName, typed.List, bitmaskOffsets)
		default:
			e.extractEncodeStatement(recordName, statement, bitmaskOffsets)
		}
	}
}

// collectEncodeBitmaskOffsets finds where presenceMaskEpochN is written into record.
//
// Takes body (*ast.BlockStmt) which holds the record writer body.
//
// Returns map[string]int64 which maps presenceMaskEpochN variable names to byte offsets.
func (e *tvASTExtractor) collectEncodeBitmaskOffsets(body *ast.BlockStmt) map[string]int64 {
	offsets := make(map[string]int64)
	ast.Inspect(body, func(node ast.Node) bool {
		switch typed := node.(type) {
		case *ast.AssignStmt:
			e.recordEncodeBitmaskAssign(typed, offsets)
		case *ast.CallExpr:
			e.recordEncodeBitmaskCall(typed, offsets)
		}
		return true
	})
	return offsets
}

// recordEncodeBitmaskAssign records a single-byte presenceMaskEpochN write to record.
//
// Takes assign (*ast.AssignStmt) which may assign a 1-byte presence mask.
// Takes offsets (map[string]int64) which collects mask variable offsets.
func (e *tvASTExtractor) recordEncodeBitmaskAssign(
	assign *ast.AssignStmt,
	offsets map[string]int64,
) {
	if len(assign.Lhs) != 1 || len(assign.Rhs) != 1 {
		return
	}
	maskName := findPresenceMaskIdent(assign.Rhs[0])
	if maskName == "" {
		return
	}
	indexExpr, ok := assign.Lhs[0].(*ast.IndexExpr)
	if !ok || !isRecordIdent(indexExpr.X) {
		return
	}
	if offset, evalOK := e.evalInt(indexExpr.Index); evalOK {
		offsets[maskName] = offset
	}
}

// recordEncodeBitmaskCall records a multi-byte LittleEndian presenceMaskEpochN write.
//
// Takes call (*ast.CallExpr) which may write a 2/4/8-byte presence mask.
// Takes offsets (map[string]int64) which collects mask variable offsets.
func (e *tvASTExtractor) recordEncodeBitmaskCall(
	call *ast.CallExpr,
	offsets map[string]int64,
) {
	if len(call.Args) != tvMinEncodeStructArgs || littleEndianWriteWidth(call.Fun) == 0 {
		return
	}
	maskName := findPresenceMaskIdent(call.Args[1])
	if maskName == "" {
		return
	}
	sliceExpr, ok := call.Args[0].(*ast.SliceExpr)
	if !ok || !isRecordIdent(sliceExpr.X) {
		return
	}
	if offset, evalOK := e.evalSliceLow(sliceExpr.Low); evalOK {
		offsets[maskName] = offset
	}
}

// extractEncodeStatement extracts one SurfEncode field access from a writer statement.
//
// Takes recordName (string) which names the schema record.
// Takes statement (ast.Stmt) which is one top-level statement in pwkWriteRecord_*.
// Takes bitmaskOffsets (map[string]int64) which maps presenceMaskEpochN to offsets.
func (e *tvASTExtractor) extractEncodeStatement(
	recordName string,
	statement ast.Stmt,
	bitmaskOffsets map[string]int64,
) {
	if ifStmt, ok := statement.(*ast.IfStmt); ok {
		e.extractEncodeIfStatement(recordName, ifStmt, bitmaskOffsets)
		return
	}
	fieldName := findItemFieldSelector(statement)
	if fieldName == "" {
		return
	}
	write := e.findRecordWrite(statement)
	if !write.found {
		return
	}
	e.surfaces = append(e.surfaces, tvSurfaceAccess{
		record:        recordName,
		field:         fieldName,
		surface:       tvSurfaceEncode,
		offset:        write.offset,
		width:         write.width,
		epochEnd:      e.epochEndForOffset(recordName, write.offset),
		bitmaskOffset: 0,
		bitmaskBit:    0,
		hasBitmask:    false,
	})
}

// extractEncodeIfStatement handles optional bitmask fields and slice/map writes.
//
// Takes recordName (string) which names the schema record.
// Takes ifStmt (*ast.IfStmt) which guards an optional or slice field write.
// Takes bitmaskOffsets (map[string]int64) which maps presenceMaskEpochN to offsets.
func (e *tvASTExtractor) extractEncodeIfStatement(
	recordName string,
	ifStmt *ast.IfStmt,
	bitmaskOffsets map[string]int64,
) {
	fieldName := findItemFieldSelector(ifStmt.Cond)
	if fieldName == "" && ifStmt.Init != nil {
		fieldName = findItemFieldSelector(ifStmt.Init)
	}
	if fieldName == "" {
		return
	}
	check := e.findPresenceMaskSet(ifStmt.Body, bitmaskOffsets)
	write := e.findRecordWrite(ifStmt.Body)
	if !write.found {
		return
	}
	if ifStmt.Init != nil && write.width == tvWidthUint32 {
		write.width = tvWidthUint64
	}
	e.surfaces = append(e.surfaces, tvSurfaceAccess{
		record:        recordName,
		field:         fieldName,
		surface:       tvSurfaceEncode,
		offset:        write.offset,
		width:         write.width,
		epochEnd:      e.epochEndForOffset(recordName, write.offset),
		bitmaskOffset: check.offset,
		bitmaskBit:    check.bit,
		hasBitmask:    check.found,
	})
}

// epochEndForOffset resolves the enclosing pwkStride_<Record>_E<K> constant for offsets
// beyond epoch 0, returning 0 for epoch-0 offsets.
//
// Takes recordName (string) which names the schema record.
// Takes offset (int64) which gives the wire byte offset within the record.
//
// Returns int64 which is 0 for epoch 0 or the enclosing epoch stride constant.
func (e *tvASTExtractor) epochEndForOffset(recordName string, offset int64) int64 {
	stride0, ok := e.constants["pwkStride_"+recordName+"_E0"]
	if !ok || offset < stride0 {
		return 0
	}
	prefix := "pwkStride_" + recordName + "_E"
	best := int64(0)
	for name, value := range e.constants {
		if !strings.HasPrefix(name, prefix) || value <= offset {
			continue
		}
		if best == 0 || value < best {
			best = value
		}
	}
	return best
}

// findPresenceMaskSet matches presenceMaskEpochN |= uint64(1) << bit in a block.
//
// Takes block (*ast.BlockStmt) which holds the optional field branch.
// Takes bitmaskOffsets (map[string]int64) which maps mask names to byte offsets.
//
// Returns tvBitmaskCheck which contains the bitmask byte offset and bit index.
func (e *tvASTExtractor) findPresenceMaskSet(
	block *ast.BlockStmt,
	bitmaskOffsets map[string]int64,
) tvBitmaskCheck {
	var found tvBitmaskCheck
	ast.Inspect(block, func(node ast.Node) bool {
		if found.found {
			return false
		}
		assign, ok := node.(*ast.AssignStmt)
		if !ok || assign.Tok != token.OR_ASSIGN || len(assign.Lhs) != 1 || len(assign.Rhs) != 1 {
			return true
		}
		maskIdent, ok := assign.Lhs[0].(*ast.Ident)
		if !ok {
			return true
		}
		bitmaskOffset, exists := bitmaskOffsets[maskIdent.Name]
		if !exists {
			return true
		}
		bit, bitOK := e.matchShiftOne(assign.Rhs[0])
		if !bitOK {
			return true
		}
		found = tvBitmaskCheck{offset: bitmaskOffset, bit: bit, found: true}
		return false
	})
	return found
}

// findRecordWrite locates the byte offset and width written into record[...] in node.
//
// Takes node (ast.Node) which holds one field write statement or block.
//
// Returns tvOffsetRead which contains the written byte offset and width.
func (e *tvASTExtractor) findRecordWrite(node ast.Node) tvOffsetRead {
	var found tvOffsetRead
	ast.Inspect(node, func(inner ast.Node) bool {
		if found.found {
			return false
		}
		read := e.matchDirectRecordWrite(inner)
		if read.found {
			found = read
			return false
		}
		return true
	})
	return found
}

// matchDirectRecordWrite matches record[off] = ..., PutUint*, copy, or pwkEncodeStruct_*.
//
// Takes node (ast.Node) which is the AST node to match.
//
// Returns tvOffsetRead which reports the written offset and width.
func (e *tvASTExtractor) matchDirectRecordWrite(node ast.Node) tvOffsetRead {
	switch typed := node.(type) {
	case *ast.AssignStmt:
		if typed.Tok != token.ASSIGN || len(typed.Lhs) != 1 {
			return tvOffsetRead{offset: 0, width: 0, found: false}
		}
		indexExpr, ok := typed.Lhs[0].(*ast.IndexExpr)
		if !ok || !isRecordIdent(indexExpr.X) {
			return tvOffsetRead{offset: 0, width: 0, found: false}
		}
		offset, evalOK := e.evalInt(indexExpr.Index)
		if !evalOK {
			return tvOffsetRead{offset: 0, width: 0, found: false}
		}
		return tvOffsetRead{offset: offset, width: tvWidthByte, found: true}
	case *ast.CallExpr:
		return e.matchCallRecordWrite(typed)
	default:
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
}

// matchCallRecordWrite matches PutUint*, copy(record[lo:hi], ...) and pwkEncodeStruct_*.
//
// Takes call (*ast.CallExpr) which is the call expression to inspect.
//
// Returns tvOffsetRead which reports the written offset and width.
func (e *tvASTExtractor) matchCallRecordWrite(call *ast.CallExpr) tvOffsetRead {
	if len(call.Args) < tvMinEncodeStructArgs {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	sliceExpr, ok := call.Args[0].(*ast.SliceExpr)
	if !ok || !isRecordIdent(sliceExpr.X) {
		return tvOffsetRead{offset: 0, width: 0, found: false}
	}
	if width := littleEndianWriteWidth(call.Fun); width > 0 {
		low, evalOK := e.evalSliceLow(sliceExpr.Low)
		if !evalOK {
			return tvOffsetRead{offset: 0, width: 0, found: false}
		}
		return tvOffsetRead{offset: low, width: width, found: true}
	}
	if isCopyOrStructEncode(call.Fun) && sliceExpr.High != nil {
		low, lowOK := e.evalSliceLow(sliceExpr.Low)
		high, highOK := e.evalInt(sliceExpr.High)
		if lowOK && highOK && high > low {
			return tvOffsetRead{offset: low, width: high - low, found: true}
		}
	}
	return tvOffsetRead{offset: 0, width: 0, found: false}
}

// jsonScalarWidth returns the wire byte width of a scalar JSONKind code.
//
// Takes kind (int64) which holds the wire.JSONKind code.
//
// Returns int64 which holds the byte width, or 0 for non-scalars.
func jsonScalarWidth(kind int64) int64 {
	switch kind {
	case tvJSONKindBool, tvJSONKindU8, tvJSONKindI8:
		return tvWidthByte
	case tvJSONKindU16, tvJSONKindI16:
		return tvWidthUint16
	case tvJSONKindU32, tvJSONKindI32, tvJSONKindF32, tvJSONKindString, tvJSONKindBytes, tvJSONKindRecord:
		return tvWidthUint32
	case tvJSONKindU64, tvJSONKindI64, tvJSONKindF64, tvJSONKindUnion, tvJSONKindSlice, tvJSONKindMap:
		return tvWidthUint64
	default:
		return 0
	}
}

// jsonTypeWireWidth returns the wire byte width of a JSONTypeSpec.
//
// Takes schema (*tvJSONSchema) which provides Structs and Enums tables.
// Takes fieldType (*tvJSONType) which describes the field's wire representation.
//
// Returns int64 which holds the wire byte width, or 0 when unknown.
func jsonTypeWireWidth(schema *tvJSONSchema, fieldType *tvJSONType) int64 {
	if width := jsonScalarWidth(fieldType.kind); width > 0 {
		return width
	}
	switch fieldType.kind {
	case tvJSONKindEnum:
		if fieldType.targetIndex >= 0 && int(fieldType.targetIndex) < len(schema.enumWidths) {
			return schema.enumWidths[fieldType.targetIndex]
		}
	case tvJSONKindStruct:
		if fieldType.targetIndex >= 0 && int(fieldType.targetIndex) < len(schema.structs) {
			return schema.structs[fieldType.targetIndex].size
		}
	case tvJSONKindArray:
		return fieldType.arrayLen * fieldType.elemStride
	}
	return 0
}

// tvReceiverTypeName returns the unqualified type identifier of a method receiver.
//
// Takes expression (ast.Expr) which holds the receiver type syntax.
//
// Returns string which names the receiver struct type.
func tvReceiverTypeName(expression ast.Expr) string {
	if star, ok := expression.(*ast.StarExpr); ok {
		expression = star.X
	}
	ident, ok := expression.(*ast.Ident)
	if !ok {
		return ""
	}
	return ident.Name
}

// classifyGetterMethod maps a View/PartialView method to its field name and kind.
//
// Takes function (*ast.FuncDecl) which holds the Go method declaration.
// Takes surface (string) which selects SurfView or SurfPartialView.
//
// Returns string which names the schema field, or empty to ignore helper methods.
// Returns string which classifies "normal", "slice-len" or "slice-range".
func classifyGetterMethod(function *ast.FuncDecl, surface string) (fieldName, getterKind string) {
	methodName := function.Name.Name
	if isIgnoredGetterName(methodName) {
		return "", ""
	}
	if surface == tvSurfaceView && returnsSingleIdent(function, "uint32") {
		if base, ok := strings.CutSuffix(methodName, "SlabReference"); ok {
			return base, tvGetterKindNormal
		}
		if base, ok := strings.CutSuffix(methodName, "Reference"); ok {
			return base, tvGetterKindNormal
		}
	}
	if base, ok := strings.CutSuffix(methodName, "Len"); ok &&
		surface == tvSurfaceView && returnsSingleIdent(function, "int") {
		return base, tvGetterKindSliceLen
	}
	if base, ok := strings.CutSuffix(methodName, "Range"); ok &&
		surface == tvSurfacePartialView && resultCount(function) == tvMinVerifyStringArgs {
		return base, tvGetterKindSliceRange
	}
	return methodName, tvGetterKindNormal
}

// isIgnoredGetterName reports whether methodName is a non-field helper method.
//
// Takes methodName (string) which names the Go method on a View or PartialView.
//
// Returns bool which is true when the method is not a schema field getter.
func isIgnoredGetterName(methodName string) bool {
	if methodName == "" {
		return true
	}
	ignoredExact := map[string]bool{
		"Decode": true, "DecodeInto": true, "StringBytes": true, "BlobBytes": true,
		"CloneStringSlab": true, "MarshalJSON": true, "AppendJSON": true,
		"AppendJSONLimits": true, "DigestTo": true, "ReferenceValid": true,
	}
	if ignoredExact[methodName] {
		return true
	}
	ignoredPrefixes := []string{"pwk", "Has", "Find", "LowerBound", "Walk"}
	for _, prefix := range ignoredPrefixes {
		if strings.HasPrefix(methodName, prefix) {
			return true
		}
	}
	ignoredSuffixes := []string{"Count", "At", "Pinned", "Bytes", "Tag", "Payload"}
	for _, suffix := range ignoredSuffixes {
		if strings.HasSuffix(methodName, suffix) {
			return true
		}
	}
	return false
}

// returnsSingleIdent reports whether function has exactly one result named want.
//
// Takes function (*ast.FuncDecl) which holds the method signature.
// Takes want (string) which names the expected result type identifier.
//
// Returns bool which is true when the signature returns a single ident matching want.
func returnsSingleIdent(function *ast.FuncDecl, want string) bool {
	if function.Type == nil || function.Type.Results == nil || len(function.Type.Results.List) != 1 {
		return false
	}
	ident, ok := function.Type.Results.List[0].Type.(*ast.Ident)
	return ok && ident.Name == want
}

// resultCount returns the total number of result values declared by function.
//
// Takes function (*ast.FuncDecl) which holds the method signature.
//
// Returns int which counts declared return values.
func resultCount(function *ast.FuncDecl) int {
	if function.Type == nil || function.Type.Results == nil {
		return 0
	}
	count := 0
	for _, field := range function.Type.Results.List {
		if len(field.Names) == 0 {
			count++
		} else {
			count += len(field.Names)
		}
	}
	return count
}

// matchRawOrExtension reports whether expression is v.raw or extension.
//
// Takes expression (ast.Expr) which is the sliced or indexed buffer.
// Takes window (tvExtensionWindow) which provides the base offset for extension.
//
// Returns int64 which is 0 for v.raw or window.start for extension.
// Returns bool which reports whether expression matched.
func matchRawOrExtension(expression ast.Expr, window tvExtensionWindow) (int64, bool) {
	switch typed := expression.(type) {
	case *ast.SelectorExpr:
		if typed.Sel.Name == "raw" {
			return 0, true
		}
	case *ast.Ident:
		if typed.Name == "extension" && window.found {
			return window.start, true
		}
	}
	return 0, false
}

// littleEndianReadWidth returns the byte width for binary.LittleEndian.Uint{16,32,64}.
//
// Takes expression (ast.Expr) which is the call target.
//
// Returns int64 which is 2, 4 or 8, or 0 if not matched.
func littleEndianReadWidth(expression ast.Expr) int64 {
	methodName, ok := littleEndianMethodName(expression)
	if !ok {
		return 0
	}
	switch methodName {
	case "Uint16":
		return tvWidthUint16
	case "Uint32":
		return tvWidthUint32
	case "Uint64":
		return tvWidthUint64
	default:
		return 0
	}
}

// littleEndianWriteWidth returns the byte width for
// binary.LittleEndian.PutUint{16,32,64}.
//
// Takes expression (ast.Expr) which is the call target.
//
// Returns int64 which is 2, 4 or 8, or 0 if not matched.
func littleEndianWriteWidth(expression ast.Expr) int64 {
	methodName, ok := littleEndianMethodName(expression)
	if !ok {
		return 0
	}
	switch methodName {
	case "PutUint16":
		return tvWidthUint16
	case "PutUint32":
		return tvWidthUint32
	case "PutUint64":
		return tvWidthUint64
	default:
		return 0
	}
}

// littleEndianMethodName extracts the method name on binary.LittleEndian.
//
// Takes expression (ast.Expr) which may select a method on binary.LittleEndian.
//
// Returns string which names the method.
// Returns bool which reports whether expression matched binary.LittleEndian.<Method>.
func littleEndianMethodName(expression ast.Expr) (string, bool) {
	outer, ok := expression.(*ast.SelectorExpr)
	if !ok {
		return "", false
	}
	inner, ok := outer.X.(*ast.SelectorExpr)
	if !ok || inner.Sel.Name != tvLittleEndian {
		return "", false
	}
	pkg, ok := inner.X.(*ast.Ident)
	if !ok || pkg.Name != tvBinaryPackage {
		return "", false
	}
	return outer.Sel.Name, true
}

// isRecordIdent reports whether expression is the identifier "record".
//
// Takes expression (ast.Expr) which is the sliced or indexed buffer.
//
// Returns bool which is true for the identifier "record".
func isRecordIdent(expression ast.Expr) bool {
	ident, ok := expression.(*ast.Ident)
	return ok && ident.Name == "record"
}

// isCopyOrStructEncode reports whether expression is copy or pwkEncodeStruct_*.
//
// Takes expression (ast.Expr) which is a call target.
//
// Returns bool which is true for copy or generated inline struct encoders.
func isCopyOrStructEncode(expression ast.Expr) bool {
	ident, ok := expression.(*ast.Ident)
	return ok && (ident.Name == "copy" || strings.HasPrefix(ident.Name, "pwkEncodeStruct_"))
}

// findPresenceMaskIdent locates a presenceMaskEpochN identifier inside expression.
//
// Takes expression (ast.Expr) which may wrap presenceMaskEpochN in a cast.
//
// Returns string which names the mask variable, or empty when absent.
func findPresenceMaskIdent(expression ast.Expr) string {
	found := ""
	ast.Inspect(expression, func(node ast.Node) bool {
		if found != "" {
			return false
		}
		ident, ok := node.(*ast.Ident)
		if ok && strings.HasPrefix(ident.Name, tvPrefixPresenceMask) {
			found = ident.Name
			return false
		}
		return true
	})
	return found
}

// findItemFieldSelector locates the first item.<Field> selector inside node.
//
// Takes node (ast.Node) which holds a statement or expression to inspect.
//
// Returns string which names the accessed field, or empty when absent.
func findItemFieldSelector(node ast.Node) string {
	found := ""
	ast.Inspect(node, func(inner ast.Node) bool {
		if found != "" {
			return false
		}
		selector, ok := inner.(*ast.SelectorExpr)
		if !ok {
			return true
		}
		ident, ok := selector.X.(*ast.Ident)
		if ok && ident.Name == "item" {
			found = selector.Sel.Name
			return false
		}
		return true
	})
	return found
}

// compareSurfaceAccess orders surface accesses deterministically for Rocq emission.
//
// Takes left (tvSurfaceAccess) which is the first access tuple.
// Takes right (tvSurfaceAccess) which is the second access tuple.
//
// Returns int which orders left relative to right.
func compareSurfaceAccess(left, right tvSurfaceAccess) int {
	if result := cmp.Compare(left.record, right.record); result != 0 {
		return result
	}
	if result := cmp.Compare(left.field, right.field); result != 0 {
		return result
	}
	if result := cmp.Compare(left.surface, right.surface); result != 0 {
		return result
	}
	return cmp.Compare(left.offset, right.offset)
}
