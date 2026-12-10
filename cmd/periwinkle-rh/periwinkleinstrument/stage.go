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
	"bytes"
	"context"
	"errors"
	"fmt"
	"go/token"
	"os"
	"path/filepath"
	"strings"

	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

// stageWriter limits the total source and generated data for one module.
type stageWriter struct {
	// root confines output to the temporary module.
	root safedisk.Sandbox

	// sourceLeft counts the input bytes still permitted.
	sourceLeft int64

	// outputLeft counts the output bytes still permitted.
	outputLeft int

	// filesLeft counts the additional files allowed in the module.
	filesLeft int

	// reuse updates existing files only when their bytes change.
	reuse bool
}

// generationOptions limits generation to the space left in the staging directory.
//
// A zero generation limit restores the default, so an exhausted budget must stop
// generation before passing any options to the compiler.
//
// Takes name (string) which selects the generated package.
// Takes emitRocqDirectives (bool) which enables verification directives.
// Takes emitDigest (bool) which enables logical digest generation.
//
// Returns []periwinkle.GenerateOption which configures the next package.
// Returns error which reports an exhausted file count or byte budget.
func (w *stageWriter) generationOptions(name string, emitRocqDirectives, emitDigest bool) ([]periwinkle.GenerateOption, error) {
	if w.outputLeft <= 0 || w.filesLeft <= 0 {
		return nil, fmt.Errorf("%w: no remaining output for %s", errBudget, name)
	}
	options := []periwinkle.GenerateOption{
		periwinkle.WithPackageOverride(name),
		periwinkle.WithEmitJSONInspect(true),
		periwinkle.WithEmitRocqDirectives(emitRocqDirectives),
		periwinkle.WithMaxGeneratedFileBytes(maxSourceBytes),
		periwinkle.WithMaxGeneratedTotalBytes(w.outputLeft),
	}
	if emitDigest {
		options = append(options, periwinkle.WithEmitDigest(true))
	}
	return options, nil
}

// writePackage writes one package without replacing another package or file.
//
// Takes name (string) which names the new package directory.
// Takes fixture (string) which identifies the schema that produced the files.
// Takes files ([]periwinkle.GeneratedFile) which lists the generated Go files.
//
// Returns StagedPackage which describes the files and digest of the generated package.
// Returns error which reports cancellation, a limit violation or a failed write.
func (w *stageWriter) writePackage(ctx context.Context, name, fixture string, files []periwinkle.GeneratedFile) (StagedPackage, error) {
	if len(files) == 0 || len(files) > w.filesLeft {
		return StagedPackage{}, fmt.Errorf("%w: %d files in %s", errBudget, len(files), name)
	}
	w.filesLeft -= len(files)
	if err := w.ensurePackageDirectory(name); err != nil {
		return StagedPackage{}, err
	}
	seen, err := w.writePackageFiles(ctx, name, files)
	if err != nil {
		return StagedPackage{}, err
	}
	if w.reuse {
		if err := pruneStalePackageFiles(w.root, name, seen); err != nil {
			return StagedPackage{}, err
		}
	}
	return StagedPackage{Name: name, RelPattern: "./" + name, SourceFixture: fixture, GeneratedSHA256: hashGeneratedFiles(files), FileCount: len(files)}, nil
}

// ensurePackageDirectory creates the staged package directory according to reuse mode.
//
// Takes name (string) which names the package directory.
//
// Returns error which reports directory creation failure.
func (w *stageWriter) ensurePackageDirectory(name string) error {
	var err error
	if w.reuse {
		err = w.root.MkdirAll(name, stageDirectoryMode)
	} else {
		err = w.root.Mkdir(name, stageDirectoryMode)
	}
	if err != nil {
		return fmt.Errorf("create staged package %s: %w", name, err)
	}
	return nil
}

// writePackageFiles validates and writes every generated file in a staged package.
//
// Takes name (string) which names the target package directory.
// Takes files ([]periwinkle.GeneratedFile) which supplies the files to write.
//
// Returns map[string]bool which records every written filename.
// Returns error which reports cancellation, invalid names, budget overflow or write
// failure.
func (w *stageWriter) writePackageFiles(ctx context.Context, name string, files []periwinkle.GeneratedFile) (map[string]bool, error) {
	seen := make(map[string]bool, len(files))
	for index := range files {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		file := &files[index]
		if !filepath.IsLocal(file.Name) || filepath.Base(file.Name) != file.Name || filepath.Ext(file.Name) != ".go" || seen[file.Name] {
			return nil, fmt.Errorf("%w: generated file %q", errInvalidPath, file.Name)
		}
		seen[file.Name] = true
		w.outputLeft -= len(file.Content)
		if w.outputLeft < 0 || len(file.Content) > maxSourceBytes {
			return nil, fmt.Errorf("%w: generated file %s", errBudget, file.Name)
		}
		path := filepath.Join(name, file.Name)
		if err := writeStageFile(w.root, path, file.Content, w.reuse); err != nil {
			return nil, fmt.Errorf("write %s: %w", path, err)
		}
	}
	return seen, nil
}

// writeStageFile writes content only when reuse is off or the existing bytes differ.
//
// Takes root (safedisk.Sandbox) which confines the write.
// Takes path (string) which names the file relative to root.
// Takes content ([]byte) which supplies the desired file bytes.
// Takes reuse (bool) which enables byte-equality skipping to keep compiler caches warm.
//
// Returns error which reports a read or write failure.
func writeStageFile(root safedisk.Sandbox, path string, content []byte, reuse bool) error {
	if reuse {
		existing, err := root.ReadFile(path)
		if err == nil && bytes.Equal(existing, content) {
			return nil
		}
		if err != nil && !errors.Is(err, os.ErrNotExist) {
			return err
		}
	}
	return root.WriteFile(path, content, stageFileMode)
}

// pruneStalePackageFiles removes files in a reused staged package that are no longer
// emitted.
//
// Takes root (safedisk.Sandbox) which confines cleanup to the staged module.
// Takes name (string) which names the staged package directory.
// Takes keep (map[string]bool) which records the active generated filenames.
//
// Returns error which reports a directory read or removal failure.
func pruneStalePackageFiles(root safedisk.Sandbox, name string, keep map[string]bool) error {
	entries, err := root.ReadDir(name)
	if err != nil {
		return fmt.Errorf("read staged package %s: %w", name, err)
	}
	for _, entry := range entries {
		if keep[entry.Name()] {
			continue
		}
		if err := root.RemoveAll(filepath.Join(name, entry.Name())); err != nil {
			return fmt.Errorf("remove stale staged file %s/%s: %w", name, entry.Name(), err)
		}
	}
	return nil
}

// stageSingleCorpusFixture generates one schema in a distinct Go package.
//
// Takes corpusRoot (safedisk.Sandbox) which confines reads to the schema fixture
// directory.
// Takes destination (*stageWriter) which receives generated files and tracks the
// remaining budget.
// Takes filename (string) which names the source fixture.
// Takes emitRocqDirectives (bool) which enables verification directives in generated Go.
//
// Returns StagedPackage which describes the files and digest of the generated package.
// Returns error which reports cancellation or a failure to prepare the generated files.
func stageSingleCorpusFixture(ctx context.Context, corpusRoot safedisk.Sandbox, destination *stageWriter, filename string, emitRocqDirectives bool) (StagedPackage, error) {
	return stageFixture(ctx, corpusRoot, destination, filename, "internal/parser/testdata/schemas/", emitRocqDirectives, false)
}

// stageFixture generates one schema file from a fixture directory in a distinct Go
// package named after the file.
//
// Takes fixtureRoot (safedisk.Sandbox) which confines reads to the fixture directory.
// Takes destination (*stageWriter) which receives generated files and tracks the
// remaining budget.
// Takes filename (string) which names the source fixture.
// Takes fixtureDirectory (string) which gives the slash-terminated directory of the
// fixture relative to the tree root, recorded as the package source.
// Takes emitRocqDirectives (bool) which enables verification directives in generated Go.
// Takes emitDigest (bool) which enables logical digest generation.
//
// Returns StagedPackage which describes the files and digest of the generated package.
// Returns error which reports cancellation or a failure to prepare the generated files.
func stageFixture(
	ctx context.Context,
	fixtureRoot safedisk.Sandbox,
	destination *stageWriter,
	filename, fixtureDirectory string,
	emitRocqDirectives, emitDigest bool,
) (StagedPackage, error) {
	name := strings.TrimSuffix(filename, ".pwk")
	if !token.IsIdentifier(name) || name == "_" || name == stageLineagePackage || name == "main" {
		return StagedPackage{}, fmt.Errorf("%w: invalid staged package name %q", errInvalidPath, name)
	}
	options, err := destination.generationOptions(name, emitRocqDirectives, emitDigest)
	if err != nil {
		return StagedPackage{}, err
	}
	raw, err := ReadRegular(fixtureRoot, filename, min(maxSourceBytes, destination.sourceLeft))
	if err != nil {
		return StagedPackage{}, err
	}
	destination.sourceLeft -= int64(len(raw))
	parsed, err := periwinkle.ParseNamedContext(ctx, filename, raw)
	if err != nil {
		return StagedPackage{}, fmt.Errorf("parse %s: %w", filename, err)
	}
	if err := context.Cause(ctx); err != nil {
		return StagedPackage{}, err
	}
	files, err := periwinkle.GenerateContext(ctx, parsed, options...)
	if err != nil {
		return StagedPackage{}, fmt.Errorf("generate %s: %w", filename, err)
	}
	return destination.writePackage(ctx, name, fixtureDirectory+filename, files)
}

// stageLineageFixture generates the canonical three-revision package.
//
// Takes destination (*stageWriter) which receives generated files and tracks the
// remaining budget.
// Takes emitRocqDirectives (bool) which enables verification directives in generated Go.
//
// Returns StagedPackage which describes the files and digest of the generated package.
// Returns error which reports cancellation or a failure to prepare the generated files.
func stageLineageFixture(ctx context.Context, destination *stageWriter, emitRocqDirectives bool) (StagedPackage, error) {
	if err := context.Cause(ctx); err != nil {
		return StagedPackage{}, err
	}
	options, err := destination.generationOptions(stageLineagePackage, emitRocqDirectives, false)
	if err != nil {
		return StagedPackage{}, err
	}
	lineage, err := buildCanonicalOracleLineage(ctx)
	if err != nil {
		return StagedPackage{}, err
	}
	files, err := periwinkle.GenerateLineageContext(ctx, lineage, options...)
	if err != nil {
		return StagedPackage{}, fmt.Errorf("generate staged lineage: %w", err)
	}
	return destination.writePackage(ctx, stageLineagePackage, "inline:lineage_fixture", files)
}
