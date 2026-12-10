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
	"bytes"
	"context"
	"errors"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
)

const (
	helperRoleVariable        = "PERIWINKLE_INSTRUMENT_PROCESS_HELPER"
	helperPIDFileVariable     = "PERIWINKLE_INSTRUMENT_PROCESS_PID_FILE"
	helperRoleCommand         = "command"
	helperRoleStubbornCommand = "stubborn-command"
	helperRoleGrandchild      = "grandchild"
	helperIdle                = 10 * time.Minute
	cleanupWait               = 30 * time.Second
	cleanupPoll               = 10 * time.Millisecond
)

func TestProcessHelper(t *testing.T) {
	role := os.Getenv(helperRoleVariable)
	if role == "" {
		t.Skip("runs only as a re-executed helper process")
	}
	switch role {
	case helperRoleGrandchild:
		signal.Ignore(os.Interrupt)
		pidFile := os.Getenv(helperPIDFileVariable)
		staged := pidFile + ".tmp"
		if err := os.WriteFile(staged, []byte(strconv.Itoa(os.Getpid())), 0o600); err != nil {
			os.Exit(1)
		}
		if err := os.Rename(staged, pidFile); err != nil {
			os.Exit(1)
		}
		time.Sleep(helperIdle)
		os.Exit(0)
	case helperRoleCommand, helperRoleStubbornCommand:
		if role == helperRoleStubbornCommand {
			signal.Ignore(os.Interrupt)
		}
		grandchild := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestProcessHelper$")
		grandchild.Env = append(os.Environ(), helperRoleVariable+"="+helperRoleGrandchild)
		if err := grandchild.Start(); err != nil {
			os.Exit(1)
		}
		_ = grandchild.Wait()
		os.Exit(0)
	default:
		os.Exit(1)
	}
}

func TestRunCommandCleansUpGrandchildren(t *testing.T) {
	t.Parallel()

	for _, testCase := range []struct {
		name string
		role string
	}{
		{name: "command exits on interrupt", role: helperRoleCommand},
		{name: "command ignores interrupt until WaitDelay", role: helperRoleStubbornCommand},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()

			pidFile := filepath.Join(t.TempDir(), "grandchild.pid")
			ctx, cancel := context.WithCancelCause(t.Context())
			defer cancel(nil)
			command := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestProcessHelper$")
			command.Env = append(os.Environ(), helperRoleVariable+"="+testCase.role, helperPIDFileVariable+"="+pidFile)

			type result struct {
				err    error
				output []byte
			}
			done := make(chan result, 1)
			go func() {
				output, err := RunCommand(ctx, command, new(bytes.Buffer))
				done <- result{err: err, output: output}
			}()

			grandchild := readHelperPID(t, pidFile)
			t.Cleanup(func() { _ = syscall.Kill(grandchild, syscall.SIGKILL) })
			require.True(t, processRunning(grandchild))
			group, err := syscall.Getpgid(grandchild)
			require.NoError(t, err)
			require.NotEqual(t, syscall.Getpgrp(), group)

			stopped := errors.New("test stopped the command")
			cancel(stopped)
			var finished result
			select {
			case finished = <-done:
			case <-time.After(cleanupWait):
				require.FailNow(t, "RunCommand did not return after cancellation")
			}
			require.ErrorIs(t, finished.err, stopped)
			require.Empty(t, finished.output)
			require.Equal(t, command.Process.Pid, group)
			require.True(t, command.SysProcAttr.Setpgid)
			require.Eventually(t, func() bool { return !processRunning(grandchild) }, cleanupWait, cleanupPoll)
		})
	}
}

func TestRunCommandKillsGroupAfterSuccess(t *testing.T) {
	t.Parallel()

	command := exec.CommandContext(t.Context(), "sh", "-c", "echo done")
	output, err := RunCommand(t.Context(), command, nil)
	require.NoError(t, err)
	require.Equal(t, "done\n", string(output))
	require.NoError(t, killCommandTree(command))
	require.NoError(t, interruptCommand(command)())
}

func TestSignalCommandTreeWithoutGroup(t *testing.T) {
	t.Parallel()

	require.NoError(t, signalCommandTree(&exec.Cmd{}, syscall.SIGINT))
	running := exec.CommandContext(t.Context(), "sleep", "60")
	require.NoError(t, running.Start())
	require.NoError(t, killCommandTree(running))
	require.Error(t, running.Wait())
	require.ErrorIs(t, signalCommandTree(running, syscall.SIGINT), os.ErrProcessDone)
}

func readHelperPID(t *testing.T, path string) int {
	t.Helper()
	var pid int
	require.Eventually(t, func() bool {
		data, err := os.ReadFile(path)
		if err != nil {
			return false
		}
		pid, err = strconv.Atoi(string(data))
		return err == nil && pid > 0
	}, cleanupWait, cleanupPoll)
	return pid
}

func processRunning(pid int) bool {
	if err := syscall.Kill(pid, 0); errors.Is(err, syscall.ESRCH) {
		return false
	}
	data, err := os.ReadFile(filepath.Join("/proc", strconv.Itoa(pid), "stat"))
	if err != nil {
		return !errors.Is(err, os.ErrNotExist) || !procAvailable()
	}
	_, after, ok := bytes.CutLast(data, []byte(")"))
	if !ok {
		return true
	}
	fields := strings.Fields(string(after))
	return len(fields) == 0 || (fields[0] != "Z" && fields[0] != "X")
}

func procAvailable() bool {
	_, err := os.Stat(filepath.Join("/proc", "self", "stat"))
	return err == nil
}
