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

//rocq:subsystem state=*rhCrashWriteFilesStore recovers=openRHCrashWriteFilesStore writes=Put reads=Get law=ack-durable,no-torn,recovers faults=crash,crash-on-write,torn-write ops=6 seeds=16 claim=P-FS-ATOMIC
package periwinkle

import (
	"bytes"
	"errors"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

var (
	rootProbeSchemas = [][]byte{
		[]byte(`package sample_pwk
schema sample

@root
type Doc record {
	ID    uint64
	Title string
	Tags  []string
}
`),
		[]byte(`package evolved_pwk
schema evolved

@open
type State enum uint8 {
	Idle   = 0
	Active = 1
}

type Pair struct {
	A uint32
	B uint32
}

@root
type Envelope record {
	State State = Idle
	Pair  Pair
	Note  ?string @nullable @since(1)
}
`),
		[]byte(`package graph_pwk
schema graph

@root
@tree
type Node record {
	Label    string
	Children []Node
}
`),
	}
)

//rocq:idempotent claim=P-PARSER-FORMAT
func rhProbeRootFormatIdempotent(raw []byte) []byte {
	formatted, err := Format(raw)
	if err == nil {
		return formatted
	}
	index := len(raw) % len(rootProbeSchemas)
	if len(raw) > 0 {
		index = int(raw[0]) % len(rootProbeSchemas)
	}
	canonical, canonicalErr := Format(rootProbeSchemas[index])
	if canonicalErr != nil {
		return nil
	}
	return canonical
}

//rocq:ensures result claim=P-CODEGEN-DET,P-PARSER-LIMITS,P-COMPAT-VET,P-COMPAT-EVOLVE
func rhProbeCompileDeterministic(pick uint8, emitTests bool) bool {
	if _, err := Generate(nil); !errors.Is(err, ErrNilSchema) {
		return false
	}

	source := rootProbeSchemas[int(pick)%len(rootProbeSchemas)]
	firstSchema, err := Parse(source)
	if err != nil {
		return false
	}
	secondSchema, err := ParseNamed("probe.pwk", source)
	if err != nil {
		return false
	}
	if firstSchema.Fingerprint() != secondSchema.Fingerprint() ||
		firstSchema.CompatibilityID() != secondSchema.CompatibilityID() {
		return false
	}
	if len(Vet(firstSchema)) != 0 || len(CheckCompatibility(firstSchema, secondSchema)) != 0 {
		return false
	}

	firstFiles, err := Generate(firstSchema, WithEmitTests(emitTests))
	if err != nil {
		return false
	}
	secondFiles, err := Generate(secondSchema, WithEmitTests(emitTests))
	if err != nil {
		return false
	}
	if len(firstFiles) != len(secondFiles) || len(firstFiles) == 0 {
		return false
	}
	for index := range firstFiles {
		if firstFiles[index].Name != secondFiles[index].Name {
			return false
		}
		if !bytes.Equal(firstFiles[index].Content, secondFiles[index].Content) {
			return false
		}
	}
	return true
}

func checkNoOutsideWritesAndNoTemporaryFiles(parentDirectory, outputDirectory string) bool {
	parentEntries, err := os.ReadDir(parentDirectory)
	if err != nil || len(parentEntries) != 1 || parentEntries[0].Name() != "out" {
		return false
	}
	outputEntries, err := os.ReadDir(outputDirectory)
	if err != nil {
		return false
	}
	for _, entry := range outputEntries {
		if strings.HasPrefix(entry.Name(), temporaryFilePrefix) {
			return false
		}
	}
	return true
}

var (
	rootProbePayloads = [][]byte{
		nil,
		{},
		[]byte("package p\n"),
		[]byte("package p\n\nconst X = 42\n"),
		{0x00, 0x01, 0xff, 0xfe, '\n'},
	}
)

//rocq:fixture tempdir directory
//rocq:ensures result claim=P-FS-CONFINED,P-FS-ATOMIC
//rocq:cost meter(atomic_temp_file) <= 2 claim=P-FS-ATOMIC
func rhProbeWriteFilesContained(directory string, pick uint8) (success bool) {
	if err := WriteFiles(nil, nil); !errors.Is(err, ErrNilRoot) {
		return false
	}

	casePick := pick % 7
	payloadPick := (pick / 7) % uint8(len(rootProbePayloads))
	payload := rootProbePayloads[payloadPick]
	outputDirectory := filepath.Join(directory, "out")
	if err := os.Mkdir(outputDirectory, 0o750); err != nil {
		return false
	}
	root, err := os.OpenRoot(outputDirectory)
	if err != nil {
		return false
	}
	defer func() { success = root.Close() == nil && success }()

	hostileNames := []string{
		"../escape.go",
		"/abs/path.go",
		filepath.Join(directory, "abs_escape.go"),
		"bad\x00name.go",
		"",
		".",
		"..",
		"sub\\escape.go",
		"sub/../escape.go",
		"bad\nname.go",
		"bad\rname.go",
		"a//b.go",
	}
	hostileName := hostileNames[int(pick)%len(hostileNames)]
	err = WriteFiles(root, []GeneratedFile{{Name: hostileName, Content: payload}})
	if !errors.Is(err, ErrInvalidPath) {
		return false
	}
	if !checkNoOutsideWritesAndNoTemporaryFiles(directory, outputDirectory) {
		return false
	}

	switch casePick {
	case 0:
		duplicateErr := WriteFiles(root, []GeneratedFile{
			{Name: "dup.go", Content: payload},
			{Name: "dup.go", Content: payload},
		})
		if !errors.Is(duplicateErr, ErrInvalidPath) {
			return false
		}
	case 1:
		outsideTarget := filepath.Join(directory, "outside.go")
		linkPath := filepath.Join(outputDirectory, "link.go")
		if symlinkErr := os.Symlink(outsideTarget, linkPath); symlinkErr != nil {
			return false
		}
		symlinkWriteErr := WriteFiles(root, []GeneratedFile{{Name: "link.go", Content: payload}})
		if !errors.Is(symlinkWriteErr, ErrInvalidPath) {
			return false
		}
	case 2:
		linkDir := filepath.Join(outputDirectory, "linkdir")
		if symlinkErr := os.Symlink(directory, linkDir); symlinkErr != nil {
			return false
		}
		parentLinkErr := WriteFiles(root, []GeneratedFile{{Name: "linkdir/escaped.go", Content: payload}})
		if parentLinkErr == nil {
			return false
		}
	case 3:
		original := []byte("package linked\n")
		targetPath := filepath.Join(outputDirectory, "hardlinked.go")
		aliasPath := filepath.Join(outputDirectory, "hardlink_alias.go")
		if writeErr := os.WriteFile(targetPath, original, 0o600); writeErr != nil {
			return false
		}
		if linkErr := os.Link(targetPath, aliasPath); linkErr != nil {
			return false
		}
		hardLinkErr := WriteFiles(root, []GeneratedFile{{Name: "hardlinked.go", Content: payload}})
		if !errors.Is(hardLinkErr, ErrInvalidPath) {
			return false
		}
		got, readErr := os.ReadFile(targetPath)
		if readErr != nil || !bytes.Equal(got, original) {
			return false
		}
	case 4:
		if createErr := os.Mkdir(filepath.Join(outputDirectory, "adir"), 0o750); createErr != nil {
			return false
		}
		directoryWriteErr := WriteFiles(root, []GeneratedFile{{Name: "adir", Content: payload}})
		if !errors.Is(directoryWriteErr, ErrInvalidPath) {
			return false
		}
	case 5:
		linkPath := filepath.Join(outputDirectory, "bad_second.go")
		if symlinkErr := os.Symlink(filepath.Join(directory, "outside_batch.go"), linkPath); symlinkErr != nil {
			return false
		}
		batchErr := WriteFiles(root, []GeneratedFile{
			{Name: "unwritten_first.go", Content: payload},
			{Name: "bad_second.go", Content: payload},
		})
		if !errors.Is(batchErr, ErrInvalidPath) {
			return false
		}
		if _, statErr := os.Lstat(filepath.Join(outputDirectory, "unwritten_first.go")); !errors.Is(statErr, os.ErrNotExist) {
			return false
		}
	default:
		if writeErr := WriteFiles(root, []GeneratedFile{
			{Name: "valid_pwk.go", Content: []byte("package initial\n")},
		}); writeErr != nil {
			return false
		}
		if writeErr := WriteFiles(root, []GeneratedFile{
			{Name: "valid_pwk.go", Content: payload},
		}); writeErr != nil {
			return false
		}
		got, readErr := os.ReadFile(filepath.Join(outputDirectory, "valid_pwk.go"))
		if readErr != nil || !bytes.Equal(got, payload) {
			return false
		}
	}

	return checkNoOutsideWritesAndNoTemporaryFiles(directory, outputDirectory)
}

//rocq:ensures result claim=P-LINEAGE-CAPS
func rhProbeLineageDeterministic(emitJSON, emitDigest, emitRocq bool) bool {
	if _, err := GenerateLineage(nil); !errors.Is(err, ErrNilLineage) {
		return false
	}
	firstRevision, err := ParseNamed("v1.pwk", rootProbeSchemas[0])
	if err != nil {
		return false
	}
	secondRevision, err := ParseNamed("v2.pwk", []byte(`package sample_pwk
schema sample

@root
type Doc record {
	ID    int64
	Title string
	Tags  []string
}
`))
	if err != nil {
		return false
	}
	forwardLineage, err := NewLineage([]LineageRevision{
		{Version: 1, Schema: firstRevision},
		{Version: 2, Schema: secondRevision},
	})
	if err != nil {
		return false
	}
	reverseLineage, err := NewLineage([]LineageRevision{
		{Version: 2, Schema: secondRevision},
		{Version: 1, Schema: firstRevision},
	})
	if err != nil {
		return false
	}
	options := []GenerateOption{
		WithEmitJSONInspect(emitJSON),
		WithEmitDigest(emitDigest),
		WithEmitRocqDirectives(emitRocq),
	}
	if len(VetLineage(forwardLineage, options...)) != 0 || len(VetLineage(reverseLineage, options...)) != 0 {
		return false
	}
	first, err := GenerateLineage(forwardLineage, options...)
	if err != nil {
		return false
	}
	second, err := GenerateLineage(reverseLineage, options...)
	if err != nil || len(first) != len(second) || len(first) == 0 {
		return false
	}
	for index := range first {
		if first[index].Name != second[index].Name || !bytes.Equal(first[index].Content, second[index].Content) {
			return false
		}
	}
	return true
}

//rocq:ensures result claim=P-LINEAGE-CAPS
func rhProbeLineageCapsValidation(maxRevisions int8) bool {
	firstRevision, err := ParseNamed("v1.pwk", rootProbeSchemas[0])
	if err != nil {
		return false
	}
	secondRevision, err := ParseNamed("v2.pwk", []byte(`package sample_pwk
schema sample

@root
type Doc record {
	ID    int64
	Title string
	Tags  []string
}
`))
	if err != nil {
		return false
	}

	if _, err := NewLineage(nil); !errors.Is(err, ErrEmptyLineage) {
		return false
	}
	if _, err := NewLineage([]LineageRevision{
		{Version: 1, Schema: firstRevision},
		{Version: 2, Schema: secondRevision},
	}, WithMaxRevisions(1)); !errors.Is(err, ErrTooManyRevisions) {
		return false
	}
	if _, err := NewLineage([]LineageRevision{
		{Version: 1, Schema: nil},
	}); !errors.Is(err, ErrNilSchema) {
		return false
	}
	if _, err := NewLineage([]LineageRevision{
		{Version: 0, Schema: firstRevision},
	}); !errors.Is(err, ErrInvalidRevisionVersion) {
		return false
	}
	if _, err := NewLineage([]LineageRevision{
		{Version: 1, Schema: firstRevision},
		{Version: 1, Schema: secondRevision},
	}); !errors.Is(err, ErrDuplicateRevisionVersion) {
		return false
	}
	if _, err := NewLineage([]LineageRevision{
		{Version: 1, Schema: firstRevision},
		{Version: 3, Schema: secondRevision},
	}); !errors.Is(err, ErrNonContiguousRevision) {
		return false
	}

	lineage, err := NewLineage([]LineageRevision{
		{Version: 2, Schema: secondRevision},
		{Version: 1, Schema: firstRevision},
	}, WithMaxRevisions(int(maxRevisions)))
	if maxRevisions == 1 {
		return errors.Is(err, ErrTooManyRevisions)
	}
	if err != nil {
		return false
	}
	latest, ok := lineage.Latest()
	if !ok || latest.Version != 2 {
		return false
	}
	revisions := lineage.Revisions()
	return len(revisions) == 2 && revisions[0].Version == 1 && revisions[1].Version == 2
}

func TestRocqProbesRoot(t *testing.T) {
	for _, emitJSON := range []bool{false, true} {
		for _, emitDigest := range []bool{false, true} {
			for _, emitRocq := range []bool{false, true} {
				require.True(t, rhProbeLineageDeterministic(emitJSON, emitDigest, emitRocq))
			}
		}
	}
	for _, capLimit := range []int8{-1, 0, 1, 2, 10} {
		require.True(t, rhProbeLineageCapsValidation(capLimit), "capLimit=%d", capLimit)
	}
	for _, sample := range rootProbeSchemas {
		once := rhProbeRootFormatIdempotent(sample)
		twice := rhProbeRootFormatIdempotent(once)
		require.Equal(t, once, twice)
	}
	invalidOnce := rhProbeRootFormatIdempotent([]byte{0xff, 0x00, '{'})
	require.Equal(t, invalidOnce, rhProbeRootFormatIdempotent(invalidOnce))

	for pick := range uint8(len(rootProbeSchemas)) {
		require.True(t, rhProbeCompileDeterministic(pick, false))
		require.True(t, rhProbeCompileDeterministic(pick, true))
	}

	for pick := range uint8(56) {
		directory := t.TempDir()
		require.True(t, rhProbeWriteFilesContained(directory, pick), "pick=%d", pick)
	}

	crashStore, err := openRHCrashWriteFilesStore(t.TempDir())
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, crashStore.Close()) })
	require.NoError(t, crashStore.Put("sample", []byte("pwk-content")))
	got, ok := crashStore.Get("sample")
	require.True(t, ok)
	require.Equal(t, []byte("pwk-content"), got)
	require.NoError(t, crashStore.Put("sample", []byte("pwk-content-updated")))
	got, ok = crashStore.Get("sample")
	require.True(t, ok)
	require.Equal(t, []byte("pwk-content-updated"), got)
}

type rhCrashWriteFilesStore struct {
	root *os.Root
}

func openRHCrashWriteFilesStore(directory string) (*rhCrashWriteFilesStore, error) {
	root, err := os.OpenRoot(directory)
	if err != nil {
		return nil, err
	}
	if err := root.Mkdir("sub", 0o755); err != nil && !os.IsExist(err) {
		_ = root.Close()
		return nil, err
	}
	return &rhCrashWriteFilesStore{root: root}, nil
}

//rocq:crash recovers=openRHCrashWriteFilesStore reads=Get ops=6 claim=P-FS-ATOMIC
func (s *rhCrashWriteFilesStore) Put(key string, value []byte) error {
	if len(value) > DefaultMaxGeneratedFileBytes {
		return ErrGeneratedOutputLimit
	}
	return WriteFiles(s.root, []GeneratedFile{
		{Name: "sub/" + key + "_aux.pwk.go", Content: value},
		{Name: key + ".pwk.go", Content: value},
	})
}

func (s *rhCrashWriteFilesStore) Get(key string) ([]byte, bool) {
	target := key + ".pwk.go"
	file, err := s.root.Open(target)
	if err != nil {
		return nil, false
	}
	content, readErr := io.ReadAll(io.LimitReader(file, DefaultMaxGeneratedFileBytes+1))
	if err := errors.Join(readErr, file.Close()); err != nil || len(content) > DefaultMaxGeneratedFileBytes {
		return nil, false
	}
	return content, true
}

func (s *rhCrashWriteFilesStore) Close() error {
	return s.root.Close()
}
