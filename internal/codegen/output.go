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
	"fmt"
	"go/token"
	"io/fs"
	"path"
	"path/filepath"
	"strings"
	"unicode/utf8"

	"piko.sh/periwinkle/internal/schema"
)

// ValidOutputPath checks a generated path before naming or writing a file.
//
// Takes name (string) which supplies the slash-separated path relative to the output
// directory.
//
// Returns bool which reports whether the path names a local file with valid UTF-8, no
// empty or dot components, and no line breaks, backslashes or NUL bytes.
//
//rocq:nopanic claim=P-FS-CONFINED
//rocq:ensures name == "" ==> !result claim=P-FS-CONFINED
//rocq:ensures name == "." ==> !result claim=P-FS-CONFINED
func ValidOutputPath(name string) bool {
	return name != "." && !strings.ContainsAny(name, "\\\x00\r\n") &&
		fs.ValidPath(name) && filepath.IsLocal(name)
}

// resolveOutputNames chooses the Go package and filename prefix for the schema.
//
// Takes definition (*schema.Schema) which holds the schema and its resolved layout.
// Takes options (Options) which selects files, names and generation limits.
//
// Returns string which names the generated package.
// Returns string which starts each generated filename.
// Returns error which reports an invalid package name or filename prefix.
func resolveOutputNames(definition *schema.Schema, options Options) (packageName, prefix string, err error) {
	packageName = cmp.Or(options.PackageOverride, definition.Package)
	if !token.IsIdentifier(packageName) || packageName == "_" {
		return "", "", ErrInvalidPackage
	}
	prefix = cmp.Or(options.FilePrefix, definition.Name, packageName)
	if !ValidOutputPath(prefix) {
		return "", "", fmt.Errorf("%w: %q", ErrInvalidPrefix, prefix)
	}
	first := path.Base(prefix)[0]
	if first >= utf8.RuneSelf || 'a' <= first && first <= 'z' ||
		'A' <= first && first <= 'Z' || '0' <= first && first <= '9' {
		return packageName, prefix, nil
	}
	return "", "", fmt.Errorf("%w: Go ignores or rejects filenames starting with %q", ErrInvalidPrefix, first)
}
