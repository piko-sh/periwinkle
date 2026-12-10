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
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"strings"
)

const (
	// digestTestTemplate checks digest agreement across value, frame and view APIs and
	// measures allocations with a reused digester.
	digestTestTemplate = `
func Fuzz{test}DigestPaths(f *testing.F) {
	f.Add({seed}(f))
	limits := wire.DefaultVerifyLimits()
	f.Fuzz(func(t *testing.T, data []byte) {
		view, err := Open{root}(data, &limits)
		if err != nil {
			return
		}
		frameSum, frameErr := Digest{root}Frame(data, &limits, nil)
		if errors.Is(frameErr, digest.ErrNewerRevision) {
			frameSum, frameErr = Digest{root}Frame(data, &limits, &digest.FrameOptions{AllowProjection: true})
		}
		decoded := view.Decode()
		valueSum, valueErr := decoded.Digest()
		if (frameErr == nil) != (valueErr == nil) {
			t.Fatalf("frame digest error %v, value digest error %v", frameErr, valueErr)
		}
		if frameErr != nil {
			return
		}
		if frameSum != valueSum {
			t.Fatalf("frame digest %x differs from value digest %x", frameSum, valueSum)
		}
		reencoded, err := Encode{root}(nil, &decoded)
		if err != nil {
			return
		}
		again, againErr := Digest{root}Frame(reencoded, &limits, nil)
		if againErr != nil || again != frameSum {
			t.Fatalf("re-encoded frame digest %x (%v) differs from %x", again, againErr, frameSum)
		}
		projected, projectedErr := Digest{root}Frame(data, &limits, &digest.FrameOptions{AllowProjection: true})
		if projectedErr != nil || projected != frameSum {
			t.Fatalf("projection digest %x (%v) differs from %x", projected, projectedErr, frameSum)
		}
	})
}

func Test{test}DigestZeroAlloc(t *testing.T) {
	data := {seed}(t)
	view, err := Open{root}(data, nil)
	if err != nil {
		t.Fatal(err)
	}
	decoded := view.Decode()
	digester := digest.NewDigester()
	run := func() {
		digester.Begin(nil)
		decoded.DigestTo(digester)
		if _, sumErr := digester.Sum(); sumErr != nil {
			t.Fatal(sumErr)
		}
		digester.Begin(nil)
		view.DigestTo(digester)
		if _, sumErr := digester.Sum(); sumErr != nil {
			t.Fatal(sumErr)
		}
	}
	run()
	if allocs := testing.AllocsPerRun(20, run); allocs != 0 {
		t.Fatalf("digests allocated %v times", allocs)
	}
	if {root}DigestAlgorithm != digest.AlgorithmV1 {
		t.Fatalf("unexpected algorithm %q", {root}DigestAlgorithm)
	}
}
`
)

// declareSource parses Go function declarations and adds them to the file.
//
// Takes source (string) which holds complete function declarations.
func (s *syntax) declareSource(source string) {
	if !s.ready() {
		return
	}
	file, err := parser.ParseFile(token.NewFileSet(), "", "package generated\n"+source, parser.SkipObjectResolution)
	if err != nil {
		s.err = fmt.Errorf("%w: parse generated tests: %w", errSyntax, err)
		return
	}
	for _, declaration := range file.Decls {
		function, ok := declaration.(*ast.FuncDecl)
		if !ok {
			s.fail("generated test source holds a declaration that is not a function")
			return
		}
		var receiver []*ast.Field
		if function.Recv != nil {
			receiver = function.Recv.List
		}
		s.function(function.Name.Name, receiver, function.Type, function.Body)
	}
}

// emitDigestTestFile generates the digest tests of a single schema.
//
// Takes generator (*emitter) which supplies the roots and the seed helpers.
//
// Returns []byte which contains the formatted Go test source.
// Returns error which reports cancellation, output limits or invalid generated syntax.
func emitDigestTestFile(generator *emitter) ([]byte, error) {
	buffer := newSyntax(generator.output, false)
	generator.forEachRoot(func() {
		replacer := strings.NewReplacer("{root}", generator.rootName, "{test}", testRootName(generator.rootName), "{seed}", generator.testSeedName())
		buffer.declareSource(replacer.Replace(digestTestTemplate))
	})
	return buffer.render(generator.packageName, false, false)
}
