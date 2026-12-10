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

package archtest

import (
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/printer"
	"go/token"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

const (
	// signatureSeparator separates a name from its type in a recorded signature.
	signatureSeparator = " "

	// signatureIndent sets the indentation of multiline signatures in YAML.
	signatureIndent = 4
)

var (
	// errInvalidSource reports missing syntax or an unreadable import.
	errInvalidSource = errors.New("invalid facade source")

	// errInternalDotImport reports an internal package whose uses have no selector.
	errInternalDotImport = errors.New("cannot identify internal types from a dot import")

	// errInternalLeak reports an exported signature that names an internal package.
	errInternalLeak = errors.New("exported signature exposes an internal package")
)

// Facade records the public APIs of Periwinkle, wire and wire/digest.
type Facade struct {
	// Periwinkle records the schema and generation API.
	Periwinkle Surface `yaml:"periwinkle"`

	// Wire records the runtime API used by generated code.
	Wire Surface `yaml:"wire"`

	// WireDigest records the logical digest API.
	WireDigest Surface `yaml:"wire/digest"`
}

// Normalise sorts each list and removes signatures repeated across build variants.
func (f *Facade) Normalise() {
	for _, surface := range []*Surface{&f.Periwinkle, &f.Wire, &f.WireDigest} {
		surface.Normalise()
	}
}

// Surface collects the exported signatures of one package across build variants.
type Surface struct {
	// Types lists exported types and aliases with their public fields.
	Types []string `yaml:"types"`

	// Functions lists exported functions without their bodies.
	Functions []string `yaml:"functions"`

	// Methods lists exported methods with their receivers.
	Methods []string `yaml:"methods"`

	// Variables lists exported variables and any explicit type.
	Variables []string `yaml:"vars"`

	// Constants lists exported constants and any explicit type.
	Constants []string `yaml:"consts"`
}

// Normalise sorts each list and removes signatures repeated across build variants.
func (s *Surface) Normalise() {
	unique := func(entries []string) []string {
		slices.Sort(entries)
		return slices.Compact(entries)
	}
	s.Types = unique(s.Types)
	s.Functions = unique(s.Functions)
	s.Methods = unique(s.Methods)
	s.Variables = unique(s.Variables)
	s.Constants = unique(s.Constants)
}

// AddFile appends exported declarations without changing the parsed file. An error leaves
// the surface unchanged.
//
// Imports without an alias use the last path component as their package name. Internal
// dot imports are rejected because their uses have no selector.
//
// Takes fileSet (*token.FileSet) which maps positions in file to source lines.
// Takes file (*ast.File) which holds a successfully parsed Go file.
//
// Returns []Leak which lists internal selectors found in exported signatures.
// Returns error which reports cancellation, nil inputs, an invalid import or a printing
// error.
func (s *Surface) AddFile(ctx context.Context, fileSet *token.FileSet, file *ast.File) ([]Leak, error) {
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	if s == nil || fileSet == nil || file == nil {
		return nil, errInvalidSource
	}
	internal, err := internalImports(ctx, file.Imports)
	if err != nil {
		return nil, err
	}
	reader := extractor{fileSet: fileSet, internal: internal, leaks: nil, surface: Surface{}}
	for _, declaration := range file.Decls {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		switch item := declaration.(type) {
		case *ast.FuncDecl:
			if item.Name.IsExported() {
				err = reader.addFunction(ctx, item)
			}
		case *ast.GenDecl:
			err = reader.addDeclarations(ctx, item)
		}
		if err != nil {
			return nil, err
		}
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	s.Types = append(s.Types, reader.surface.Types...)
	s.Functions = append(s.Functions, reader.surface.Functions...)
	s.Methods = append(s.Methods, reader.surface.Methods...)
	s.Variables = append(s.Variables, reader.surface.Variables...)
	s.Constants = append(s.Constants, reader.surface.Constants...)
	return reader.leaks, nil
}

// Leak locates an internal package selector in an exported signature.
type Leak struct {
	// Name combines the local import name and the selected identifier.
	Name string

	// Line identifies the selector's source line.
	Line int
}

// extractor tracks one source file without retaining its syntax in the snapshot.
type extractor struct {
	// fileSet maps syntax positions to source lines.
	fileSet *token.FileSet

	// internal identifies imports whose types must stay private.
	internal map[string]bool

	// leaks collects internal selectors in declaration order.
	leaks []Leak

	// surface accumulates signatures until the file has been processed.
	surface Surface
}

// addFunction records a function or method signature without its documentation or body.
//
// Takes declaration (*ast.FuncDecl) which declares the exported function or method.
//
// Returns error which reports cancellation or a printing failure.
func (e *extractor) addFunction(ctx context.Context, declaration *ast.FuncDecl) error {
	signature, err := e.render(ctx, &ast.FuncDecl{
		Recv: declaration.Recv,
		Name: declaration.Name,
		Type: declaration.Type,
	})
	if err != nil {
		return err
	}
	if declaration.Recv == nil {
		e.surface.Functions = append(e.surface.Functions, signature)
	} else {
		e.surface.Methods = append(e.surface.Methods, signature)
	}
	return nil
}

// addDeclarations records the exported names in a declaration group.
//
// Takes declaration (*ast.GenDecl) which groups types, variables or constants.
//
// Returns error which reports cancellation or a printing failure.
func (e *extractor) addDeclarations(ctx context.Context, declaration *ast.GenDecl) error {
	for _, specification := range declaration.Specs {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		switch item := specification.(type) {
		case *ast.TypeSpec:
			if !item.Name.IsExported() {
				continue
			}
			signature, err := e.typeSignature(ctx, item)
			if err != nil {
				return err
			}
			e.surface.Types = append(e.surface.Types, signature)
		case *ast.ValueSpec:
			if err := e.addValues(ctx, declaration.Tok, item); err != nil {
				return err
			}
		}
	}
	return nil
}

// addValues records exported constants or variables with their explicit type.
//
// Takes kind (token.Token) which distinguishes constants from variables.
// Takes specification (*ast.ValueSpec) which lists names sharing the type.
//
// Returns error which reports cancellation or a printing failure.
func (e *extractor) addValues(ctx context.Context, kind token.Token, specification *ast.ValueSpec) error {
	if !slices.ContainsFunc(specification.Names, (*ast.Ident).IsExported) {
		return nil
	}
	suffix := ""
	if specification.Type != nil {
		typeName, err := e.render(ctx, specification.Type)
		if err != nil {
			return err
		}
		suffix = signatureSeparator + typeName
	}
	for _, name := range specification.Names {
		if !name.IsExported() {
			continue
		}
		if kind == token.CONST {
			e.surface.Constants = append(e.surface.Constants, name.Name+suffix)
		} else {
			e.surface.Variables = append(e.surface.Variables, name.Name+suffix)
		}
	}
	return nil
}

// typeSignature records type parameters and distinguishes aliases from defined types.
//
// Takes specification (*ast.TypeSpec) which declares the exported type.
//
// Returns string which contains the type name, constraints and public definition.
// Returns error which reports cancellation or a printing failure.
func (e *extractor) typeSignature(ctx context.Context, specification *ast.TypeSpec) (string, error) {
	name := specification.Name.Name
	if specification.TypeParams != nil {
		var parameters []string
		for _, field := range specification.TypeParams.List {
			constraint, err := e.render(ctx, field.Type)
			if err != nil {
				return "", err
			}
			for _, parameter := range field.Names {
				parameters = append(parameters, parameter.Name+signatureSeparator+constraint)
			}
		}
		name += "[" + strings.Join(parameters, ", ") + "]"
	}
	if specification.Assign.IsValid() {
		name += " ="
	}
	if structure, ok := specification.Type.(*ast.StructType); ok {
		return e.structSignature(ctx, name, structure.Fields)
	}
	underlying, err := e.render(ctx, specification.Type)
	if err != nil {
		return "", err
	}
	return name + signatureSeparator + underlying, nil
}

// structSignature preserves exported fields and embeddings in declaration order.
//
// Takes name (string) which includes type parameters and any alias marker.
// Takes fields (*ast.FieldList) which holds the declared fields.
//
// Returns string which describes the public fields or an opaque struct.
// Returns error which reports cancellation or a printing failure.
func (e *extractor) structSignature(ctx context.Context, name string, fields *ast.FieldList) (string, error) {
	var entries []string
	for _, field := range fields.List {
		if !exportedField(field) {
			continue
		}
		fieldType, err := e.render(ctx, field.Type)
		if err != nil {
			return "", err
		}
		if len(field.Names) == 0 {
			entries = append(entries, fieldType)
		}
		for _, identifier := range field.Names {
			if identifier.IsExported() {
				entries = append(entries, identifier.Name+signatureSeparator+fieldType)
			}
		}
	}
	if len(entries) == 0 {
		return name + " struct", nil
	}
	return name + " struct{" + strings.Join(entries, "; ") + "}", nil
}

// render prints a signature and records any selectors of internal packages.
//
// Takes node (ast.Node) which holds the type expression or bodyless declaration.
//
// Returns string which contains the printed Go syntax.
// Returns error which reports cancellation or a printing failure.
func (e *extractor) render(ctx context.Context, node ast.Node) (string, error) {
	if err := context.Cause(ctx); err != nil {
		return "", err
	}
	if len(e.internal) != 0 {
		ast.PreorderStack(node, nil, e.inspect)
	}
	var output strings.Builder
	config := printer.Config{Mode: printer.UseSpaces, Tabwidth: signatureIndent, Indent: 0}
	if err := config.Fprint(&output, e.fileSet, node); err != nil {
		return "", fmt.Errorf("print exported signature: %w", err)
	}
	return output.String(), nil
}

// inspect checks selector expressions while skipping private members of nested types.
//
// Takes node (ast.Node) which identifies the current syntax node.
// Takes parents ([]ast.Node) which lists the enclosing nodes from the root.
//
// Returns bool which reports whether the walk should inspect the children.
func (e *extractor) inspect(node ast.Node, parents []ast.Node) bool {
	switch item := node.(type) {
	case *ast.Field:
		if len(parents) >= 2 {
			switch parents[len(parents)-2].(type) {
			case *ast.StructType:
				return exportedField(item)
			case *ast.InterfaceType:
				return len(item.Names) == 0 || item.Names[0].IsExported()
			}
		}
	case *ast.SelectorExpr:
		identifier, ok := item.X.(*ast.Ident)
		if ok && e.internal[identifier.Name] {
			e.leaks = append(e.leaks, Leak{
				Name: identifier.Name + "." + item.Sel.Name,
				Line: e.fileSet.Position(item.Pos()).Line,
			})
		}
	case *ast.BlockStmt:
		return false
	}
	return true
}

// PackageSurface records the exported API of the non-test Go files in one directory.
//
// Takes directory (string) which holds the package sources.
//
// Returns Surface which is normalised.
// Returns error which reports an unreadable or invalid file, cancellation, or an exported
// signature that exposes an internal package.
func PackageSurface(ctx context.Context, directory string) (Surface, error) {
	entries, err := os.ReadDir(directory)
	if err != nil {
		return Surface{}, err
	}
	fileSet := token.NewFileSet()
	var surface Surface
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		filename := filepath.Join(directory, name)
		file, err := parser.ParseFile(fileSet, filename, nil, parser.SkipObjectResolution)
		if err != nil {
			return Surface{}, err
		}
		leaks, err := surface.AddFile(ctx, fileSet, file)
		if err != nil {
			return Surface{}, fmt.Errorf("inspect %s: %w", filename, err)
		}
		if len(leaks) > 0 {
			return Surface{}, fmt.Errorf("%w: %s %v", errInternalLeak, filename, leaks)
		}
	}
	surface.Normalise()
	return surface, nil
}

// exportedField checks named fields and the base name of an embedded type.
//
// Takes field (*ast.Field) which declares one or more struct fields.
//
// Returns bool which reports whether the declaration exposes any field.
func exportedField(field *ast.Field) bool {
	if len(field.Names) != 0 {
		return slices.ContainsFunc(field.Names, (*ast.Ident).IsExported)
	}
	expression := field.Type
	for {
		switch item := expression.(type) {
		case *ast.StarExpr:
			expression = item.X
		case *ast.IndexExpr:
			expression = item.X
		case *ast.IndexListExpr:
			expression = item.X
		case *ast.SelectorExpr:
			return item.Sel.IsExported()
		case *ast.Ident:
			return item.IsExported()
		default:
			return false
		}
	}
}

// internalImports finds the local names of internal packages imported by one file.
//
// Takes imports ([]*ast.ImportSpec) which lists the file's imports.
//
// Returns map[string]bool which recognises internal package names and aliases.
// Returns error which reports cancellation, invalid paths or internal dot imports.
func internalImports(ctx context.Context, imports []*ast.ImportSpec) (map[string]bool, error) {
	internal := make(map[string]bool)
	for _, specification := range imports {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		importPath, err := strconv.Unquote(specification.Path.Value)
		if err != nil {
			return nil, fmt.Errorf("%w: import %s: %w", errInvalidSource, specification.Path.Value, err)
		}
		if !strings.Contains("/"+importPath+"/", "/internal/") {
			continue
		}
		name := path.Base(importPath)
		if specification.Name != nil {
			name = specification.Name.Name
		}
		switch name {
		case ".":
			return nil, fmt.Errorf("%w: %s", errInternalDotImport, importPath)
		case "_":
			continue
		default:
			internal[name] = true
		}
	}
	return internal, nil
}
