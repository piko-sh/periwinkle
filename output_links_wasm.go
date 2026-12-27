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

//go:build (js && wasm) || wasip1

package periwinkle

import (
	"fmt"
	"io/fs"
	"os"
	"syscall"
)

const (
	// directorySyncSupported is false because WebAssembly targets cannot sync a directory.
	directorySyncSupported = false
)

// validateOutputLinks requires exactly one hard link to an existing file.
//
// Takes target (string) which names the relative destination.
// Takes info (fs.FileInfo) which holds the metadata from Lstat.
//
// Returns error which wraps ErrInvalidPath when the link count is absent or unsafe.
//
//rocq:requires info != nil claim=P-FS-CONFINED
func validateOutputLinks(_ *os.Root, target string, info fs.FileInfo) error {
	stat, ok := info.Sys().(*syscall.Stat_t)
	if !ok || stat == nil || stat.Nlink != 1 {
		return fmt.Errorf("%w: expected one link to %q", ErrInvalidPath, target)
	}
	return nil
}
