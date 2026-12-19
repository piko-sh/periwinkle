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

//go:build !unix

package periwinkleinstrument

import "piko.sh/safedisk"

// lockFile leaves the stage unlocked on this platform.
//
// Callers must serialise runs that share a stable stage.
//
// Takes handle (safedisk.FileHandle) which is an open file that is left unlocked.
//
// Returns error which is always nil.
func lockFile(handle safedisk.FileHandle) error {
	_ = handle
	return nil
}
