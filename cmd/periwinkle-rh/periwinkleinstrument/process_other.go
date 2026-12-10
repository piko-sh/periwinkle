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

import (
	"errors"
	"os"
	"os/exec"
)

// startInOwnProcessGroup leaves the command unchanged on systems without Unix process
// groups.
func startInOwnProcessGroup(_ *exec.Cmd) {}

// interruptCommandTree sends an interrupt to the command.
//
// Takes command (*exec.Cmd) which is the subprocess.
//
// Returns error which reports a failed or unsupported signal.
func interruptCommandTree(command *exec.Cmd) error {
	if command.Process == nil {
		return nil
	}
	return command.Process.Signal(os.Interrupt)
}

// killCommandTree kills the command if it is still running.
//
// Takes command (*exec.Cmd) which is the subprocess.
//
// Returns error which reports a failed kill or is nil if the command has finished.
func killCommandTree(command *exec.Cmd) error {
	if command.Process == nil {
		return nil
	}
	err := command.Process.Kill()
	if errors.Is(err, os.ErrProcessDone) {
		return nil
	}
	return err
}
