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
	"os"
	"os/exec"
	"syscall"
)

// startInOwnProcessGroup puts the command in a new process group so a signal reaches all
// processes that remain in the group.
//
// Takes command (*exec.Cmd) which is the subprocess, before it starts.
func startInOwnProcessGroup(command *exec.Cmd) {
	if command.SysProcAttr == nil {
		command.SysProcAttr = new(syscall.SysProcAttr)
	}
	command.SysProcAttr.Setpgid = true
	setParentDeathSignal(command.SysProcAttr)
}

// interruptCommandTree sends an interrupt to the command and its process group.
//
// Takes command (*exec.Cmd) which is the subprocess.
//
// Returns error which reports a signal failure or os.ErrProcessDone for a vanished
// process or group. An unstarted command returns nil.
func interruptCommandTree(command *exec.Cmd) error {
	return signalCommandTree(command, syscall.SIGINT)
}

// killCommandTree kills every process still left in the command's process group.
//
// Call it after Wait returns. Once the group is empty, an unrelated process may reuse the
// group ID before the signal is sent.
//
// Takes command (*exec.Cmd) which is the subprocess.
//
// Returns error which reports a failed signal or is nil if the group is empty.
func killCommandTree(command *exec.Cmd) error {
	err := signalCommandTree(command, syscall.SIGKILL)
	if errors.Is(err, os.ErrProcessDone) {
		return nil
	}
	return err
}

// signalCommandTree sends signal to the process group the command leads, or to the
// command alone when it was not started in its own group.
//
// Takes command (*exec.Cmd) which is the subprocess.
// Takes signal (syscall.Signal) which is the signal to send.
//
// Returns error which reports a signal failure or os.ErrProcessDone for a vanished
// process or group. An unstarted command returns nil.
func signalCommandTree(command *exec.Cmd, signal syscall.Signal) error {
	if command.Process == nil {
		return nil
	}
	if command.SysProcAttr == nil || !command.SysProcAttr.Setpgid || command.Process.Pid <= 0 {
		return command.Process.Signal(signal)
	}
	err := syscall.Kill(-command.Process.Pid, signal)
	if errors.Is(err, syscall.ESRCH) {
		return os.ErrProcessDone
	}
	return err
}
