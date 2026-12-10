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

package periwinkleinstrument

import (
	"errors"
	"syscall"

	"piko.sh/safedisk"
)

// lockFile takes an exclusive lock on handle without waiting. Closing the handle releases
// the lock, including when the process ends.
//
// Takes handle (safedisk.FileHandle) which is an open file.
//
// Returns error which wraps ErrStageBusy when another process holds the lock, or reports
// a failure to lock the file.
func lockFile(handle safedisk.FileHandle) error {
	err := syscall.Flock(int(handle.Fd()), syscall.LOCK_EX|syscall.LOCK_NB)
	if errors.Is(err, syscall.EWOULDBLOCK) {
		return ErrStageBusy
	}
	return err
}
