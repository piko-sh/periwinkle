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

package schema

const (
	// WireImportPath is the import path of the runtime package that generated Go code uses.
	WireImportPath = "piko.sh/periwinkle/wire"

	// DigestImportPath names the runtime used by generated logical digests.
	DigestImportPath = WireImportPath + "/digest"
)

const (
	// importIndexBinary selects the encoding/binary package.
	importIndexBinary = iota

	// importIndexBytes selects the bytes package.
	importIndexBytes

	// importIndexCmp selects the cmp package.
	importIndexCmp

	// importIndexDigest selects the logical digest runtime.
	importIndexDigest

	// importIndexErrors selects the errors package.
	importIndexErrors

	// importIndexFmt selects the fmt package.
	importIndexFmt

	// importIndexHex selects the encoding/hex package.
	importIndexHex

	// importIndexIter selects the iter package.
	importIndexIter

	// importIndexMath selects the math package.
	importIndexMath

	// importIndexSlices selects the slices package.
	importIndexSlices

	// importIndexStrconv selects the strconv package.
	importIndexStrconv

	// importIndexStrings selects the strings package.
	importIndexStrings

	// importIndexSync selects the sync package.
	importIndexSync

	// importIndexTesting selects the testing package.
	importIndexTesting

	// importIndexUTF8 selects the unicode/utf8 package.
	importIndexUTF8

	// importIndexWire selects the wire runtime.
	importIndexWire

	// GeneratedGoImportCount counts the packages available to generated code.
	GeneratedGoImportCount
)

// GoImport describes a package that generated Go code can import.
type GoImport struct {
	// Name is the package name that generated code refers to.
	Name string

	// Path is the import path.
	Path string

	// Optional marks imports used only by generated tests, JSON inspection or logical
	// digests. A conflicting name prevents generation only when the requested output needs
	// the import.
	Optional bool
}

var (
	// generatedGoImports lists every package that generated Go code can import.
	generatedGoImports = [GeneratedGoImportCount]GoImport{
		importIndexBinary:  {Name: "binary", Path: "encoding/binary", Optional: false},
		importIndexBytes:   {Name: "bytes", Path: "bytes", Optional: false},
		importIndexCmp:     {Name: "cmp", Path: "cmp", Optional: false},
		importIndexDigest:  {Name: "digest", Path: DigestImportPath, Optional: true},
		importIndexErrors:  {Name: "errors", Path: "errors", Optional: false},
		importIndexFmt:     {Name: "fmt", Path: "fmt", Optional: false},
		importIndexHex:     {Name: "hex", Path: "encoding/hex", Optional: true},
		importIndexIter:    {Name: "iter", Path: "iter", Optional: false},
		importIndexMath:    {Name: "math", Path: "math", Optional: false},
		importIndexSlices:  {Name: "slices", Path: "slices", Optional: false},
		importIndexStrconv: {Name: "strconv", Path: "strconv", Optional: false},
		importIndexStrings: {Name: "strings", Path: "strings", Optional: false},
		importIndexSync:    {Name: "sync", Path: "sync", Optional: false},
		importIndexTesting: {Name: "testing", Path: "testing", Optional: true},
		importIndexUTF8:    {Name: "utf8", Path: "unicode/utf8", Optional: false},
		importIndexWire:    {Name: "wire", Path: WireImportPath, Optional: false},
	}
)

// GeneratedGoImport finds a package that generated Go code can import.
//
// Takes name (string) which is the package name used in generated code.
//
// Returns GoImport which describes the package.
// Returns bool which is false when generated code never imports a package of that name.
func GeneratedGoImport(name string) (GoImport, bool) {
	index, found := GeneratedGoImportIndex(name)
	if !found {
		return GoImport{}, false
	}
	return generatedGoImports[index], true
}

// GeneratedGoImportIndex maps a generated package name to its index in the import table.
//
// Takes name (string) which is the package name used in generated code.
//
// Returns int which is the index in the table, or -1 when unknown.
// Returns bool which is true when generated code can import the package.
func GeneratedGoImportIndex(name string) (int, bool) {
	switch name {
	case "binary":
		return importIndexBinary, true
	case "bytes":
		return importIndexBytes, true
	case "cmp":
		return importIndexCmp, true
	case "digest":
		return importIndexDigest, true
	case "errors":
		return importIndexErrors, true
	case "fmt":
		return importIndexFmt, true
	case "hex":
		return importIndexHex, true
	case "iter":
		return importIndexIter, true
	case "math":
		return importIndexMath, true
	case "slices":
		return importIndexSlices, true
	case "strconv":
		return importIndexStrconv, true
	case "strings":
		return importIndexStrings, true
	case "sync":
		return importIndexSync, true
	case "testing":
		return importIndexTesting, true
	case "utf8":
		return importIndexUTF8, true
	case "wire":
		return importIndexWire, true
	default:
		return -1, false
	}
}

// GeneratedGoImportByIndex looks up a generated import by table index.
//
// An index outside the import table causes a panic.
//
// Takes index (int) which must be a valid index returned by GeneratedGoImportIndex.
//
// Returns GoImport which describes the package.
func GeneratedGoImportByIndex(index int) GoImport {
	return generatedGoImports[index]
}
