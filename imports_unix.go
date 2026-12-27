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

//go:build unix

package periwinkle

import (
	"os"
	"syscall"
)

// openSchemaFile opens name below root for reading without blocking on special files.
//
// O_NONBLOCK stops the open from waiting for a writer when the entry was swapped for a
// named pipe after the caller checked it. Reads from regular files ignore the flag.
//
// Takes root (*os.Root) which confines the open.
// Takes name (string) which names the clean relative file.
//
// Returns *os.File which the caller must close.
// Returns error which reports an open failure.
//
//rocq:requires root != nil claim=P-IMPORT-LOADER
//rocq:inline claim=P-IMPORT-LOADER
func openSchemaFile(root *os.Root, name string) (*os.File, error) {
	return root.OpenFile(name, os.O_RDONLY|syscall.O_NONBLOCK, 0)
}
