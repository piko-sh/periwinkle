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

package periwinkle

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"syscall"
)

const (
	// directorySyncSupported skips the directory sync, so publication ends at rename.
	directorySyncSupported = false
)

// validateOutputLinks reads the hard link count from a Windows file handle.
//
// Takes root (*os.Root) which confines the lookup.
// Takes target (string) which names the relative destination.
//
// Returns error which reports an unsafe link count or a file handle failure.
func validateOutputLinks(root *os.Root, target string, _ fs.FileInfo) (err error) {
	file, err := root.Open(target)
	if err != nil {
		return fmt.Errorf("open %q for link check: %w", target, err)
	}
	defer func() { err = errors.Join(err, file.Close()) }()
	connection, err := file.SyscallConn()
	if err != nil {
		return fmt.Errorf("access %q handle: %w", target, err)
	}
	var data syscall.ByHandleFileInformation
	var readErr error
	controlErr := connection.Control(func(handle uintptr) { readErr = syscall.GetFileInformationByHandle(syscall.Handle(handle), &data) })
	if err := errors.Join(controlErr, readErr); err != nil {
		return fmt.Errorf("check links to %q: %w", target, err)
	}
	if data.NumberOfLinks != 1 {
		return fmt.Errorf("%w: expected one link to %q", ErrInvalidPath, target)
	}
	return nil
}
