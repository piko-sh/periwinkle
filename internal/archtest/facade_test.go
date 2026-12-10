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

package archtest_test

import (
	"context"
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/archtest"
)

func parseFacadeSource(t *testing.T, source string) (*token.FileSet, *ast.File) {
	t.Helper()
	fileSet := token.NewFileSet()
	file, err := parser.ParseFile(fileSet, "sample.go", source, parser.SkipObjectResolution)
	require.NoError(t, err)
	return fileSet, file
}

func TestSurfaceEmbeddedFields(t *testing.T) {
	t.Parallel()
	fileSet, file := parseFacadeSource(t, `package sample
import private "example.com/internal/types"
type Published[T, U any] struct {
	Metadata
	*private.Pair[T, U]
	private.Entry[T]
	hidden
	*cache[private.State]
	Field, hiddenField private.Value
}
type Opaque struct { hidden private.State }
type Pointer[T any] = *Published[T, T]
type Metadata struct{}
type hidden int
type cache[T any] struct{}
`)
	var surface archtest.Surface
	leaks, err := surface.AddFile(t.Context(), fileSet, file)
	require.NoError(t, err)
	require.Equal(t, []string{
		"Published[T any, U any] struct{Metadata; *private.Pair[T, U]; private.Entry[T]; Field private.Value}",
		"Opaque struct",
		"Pointer[T any] = *Published[T, T]",
		"Metadata struct",
	}, surface.Types)
	require.Equal(t, []archtest.Leak{
		{Name: "private.Pair", Line: 5},
		{Name: "private.Entry", Line: 6},
		{Name: "private.Value", Line: 9},
	}, leaks)
}

func TestSurfaceInternalSelectors(t *testing.T) {
	t.Parallel()
	fileSet, file := parseFacadeSource(t, `package sample
import (
	"example.com/internal/store"
	mystore "example.com/myinternal/store"
)
type hidden store.Hidden
type Record struct { Name mystore.Name }
type Label[T store.Constraint] store.Label[T]
type Alias = store.External
var hiddenVariable store.Value
var Public, private store.Value
const PublicCode store.Code = 1
const Inferred = store.CodeValue
func hiddenFunction() store.Value { return private }
func Expose(input store.Input) store.Output { return store.Compute(input) }
func (r Record) Read() mystore.Value { return store.Fetch(r) }
`)
	var surface archtest.Surface
	leaks, err := surface.AddFile(t.Context(), fileSet, file)
	require.NoError(t, err)
	require.Equal(t, []archtest.Leak{
		{Name: "store.Constraint", Line: 8},
		{Name: "store.Label", Line: 8},
		{Name: "store.External", Line: 9},
		{Name: "store.Value", Line: 11},
		{Name: "store.Code", Line: 12},
		{Name: "store.Input", Line: 15},
		{Name: "store.Output", Line: 15},
	}, leaks)
	require.Equal(t, archtest.Surface{
		Types:     []string{"Record struct{Name mystore.Name}", "Label[T store.Constraint] store.Label[T]", "Alias = store.External"},
		Functions: []string{"func Expose(input store.Input) store.Output"},
		Methods:   []string{"func (r Record) Read() mystore.Value"},
		Variables: []string{"Public store.Value"},
		Constants: []string{"PublicCode store.Code", "Inferred"},
	}, surface)
}

func TestSurfaceNestedSignatures(t *testing.T) {
	t.Parallel()
	fileSet, file := parseFacadeSource(t, "package sample\nimport `example.com/internal/work`\n"+`
type Runner interface {
	Run(input work.Input) error
	hidden(work.Secret)
}
func Accept(value struct { Other work.Public; hidden work.Secret }) {}
`)
	var surface archtest.Surface
	leaks, err := surface.AddFile(t.Context(), fileSet, file)
	require.NoError(t, err)
	require.Equal(t, []archtest.Leak{
		{Name: "work.Input", Line: 5},
		{Name: "work.Public", Line: 8},
	}, leaks)
	require.NotContains(t, surface.Types[0], "\t")
}

func TestFacadeNormaliseBuildVariants(t *testing.T) {
	t.Parallel()
	var facade archtest.Facade
	for _, name := range []string{"Zulu", "Alpha", "Zulu"} {
		fileSet, file := parseFacadeSource(t, "package sample\nimport _ \"example.com/internal/setup\"\ntype "+name+" int"+`
type Record struct{}
func Read() {}
func (value Record) Method() {}
const Constant = 1
var Variable int
`)
		for _, surface := range []*archtest.Surface{&facade.Periwinkle, &facade.Wire} {
			leaks, err := surface.AddFile(t.Context(), fileSet, file)
			require.NoError(t, err)
			require.Empty(t, leaks)
		}
	}
	facade.Normalise()
	want := archtest.Surface{
		Types:     []string{"Alpha int", "Record struct", "Zulu int"},
		Functions: []string{"func Read()"},
		Methods:   []string{"func (value Record) Method()"},
		Constants: []string{"Constant"},
		Variables: []string{"Variable int"},
	}
	require.Equal(t, archtest.Facade{Periwinkle: want, Wire: want}, facade)
}

func TestSurfaceRejectsInvalidSource(t *testing.T) {
	t.Parallel()
	fileSet, file := parseFacadeSource(t, `package sample
import . "example.com/internal/store"
type Published Record
`)
	var surface archtest.Surface
	_, err := surface.AddFile(t.Context(), fileSet, file)
	require.ErrorContains(t, err, "dot import")
	file.Imports[0].Path.Value = "bad"
	_, err = surface.AddFile(t.Context(), fileSet, file)
	require.ErrorContains(t, err, "invalid facade source")
	_, err = surface.AddFile(t.Context(), nil, file)
	require.Error(t, err)
	_, err = surface.AddFile(t.Context(), fileSet, nil)
	require.Error(t, err)
	require.Empty(t, surface)
}

func TestSurfaceCancellation(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancelCause(t.Context())
	cause := errors.New("source changed")
	cancel(cause)
	fileSet, file := parseFacadeSource(t, "package sample\ntype Record struct{}")
	var surface archtest.Surface
	_, err := surface.AddFile(ctx, fileSet, file)
	require.ErrorIs(t, err, cause)
	require.Empty(t, surface)
}

func TestPackageSurfaceReadsOnlyLibraryFiles(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	writeSource := func(name, source string) {
		require.NoError(t, os.WriteFile(filepath.Join(directory, name), []byte(source), 0o600))
	}
	writeSource("b.go", "package sample\n\nfunc B() {}\n")
	writeSource("a.go", "package sample\n\nfunc A() {}\n")
	writeSource("a_test.go", "package sample\n\nfunc Test() {}\n")

	surface, err := archtest.PackageSurface(t.Context(), directory)
	require.NoError(t, err)
	require.Equal(t, []string{"func A()", "func B()"}, surface.Functions)

	writeSource("leak.go", `package sample

import "example.com/internal/store"

func Leak() store.Value { return store.Value{} }
`)
	_, err = archtest.PackageSurface(t.Context(), directory)
	require.ErrorContains(t, err, "exposes an internal package")

	_, err = archtest.PackageSurface(t.Context(), filepath.Join(directory, "missing"))
	require.ErrorIs(t, err, os.ErrNotExist)
}
