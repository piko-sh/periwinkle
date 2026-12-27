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

package main

import (
	"bytes"
	"context"
	"errors"
	"io"
	"os"
	"os/exec"
	"syscall"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
)

func TestInterruptedStandardInput(t *testing.T) {
	const child = "PERIWINKLE_TEST_PIPE"
	if os.Getenv(child) == "1" {
		input := processInput{
			Reader:    io.TeeReader(os.Stdin, os.Stdout),
			interrupt: exitOnInterrupt,
		}
		os.Exit(run([]string{"fmt"}, input, os.Stdout, os.Stderr))
	}

	for _, interrupt := range []os.Signal{os.Interrupt, syscall.SIGTERM} {
		t.Run(interrupt.String(), func(t *testing.T) {
			program, err := os.Executable()
			require.NoError(t, err)
			ctx, cancel := context.WithTimeoutCause(t.Context(), 10*time.Second, errors.New("CLI did not exit on signal"))
			defer cancel()
			command := exec.CommandContext(ctx, program, "-test.run=^TestInterruptedStandardInput$")
			command.Env = append(os.Environ(), child+"=1")
			var standardError bytes.Buffer
			command.Stderr = &standardError
			writer, err := command.StdinPipe()
			require.NoError(t, err)
			reader, err := command.StdoutPipe()
			require.NoError(t, err)
			require.NoError(t, command.Start())
			waited := false
			defer func() {
				if !waited {
					cancel()
					require.Error(t, command.Wait())
				}
			}()
			_, err = io.WriteString(writer, "p")
			require.NoError(t, err)
			var received [1]byte
			_, err = io.ReadFull(reader, received[:])
			require.NoError(t, err)
			require.Equal(t, byte('p'), received[0])
			require.NoError(t, command.Process.Signal(interrupt))
			err = command.Wait()
			waited = true
			require.NoError(t, context.Cause(ctx))
			var exitError *exec.ExitError
			require.ErrorAs(t, err, &exitError)
			require.Equal(t, exitInternal, exitError.ExitCode())
			require.Contains(t, standardError.String(), "periwinkle: "+interrupt.String()+" signal received")
		})
	}
}

func TestEmptyProcessArguments(t *testing.T) {
	const child = "PERIWINKLE_TEST_EMPTY_ARGUMENTS"
	if os.Getenv(child) == "1" {
		os.Args = nil
		main()
		return
	}
	program, err := os.Executable()
	require.NoError(t, err)
	cmd := exec.CommandContext(t.Context(), program, "-test.run=^TestEmptyProcessArguments$")
	cmd.Env = append(os.Environ(), child+"=1")
	stderr, err := cmd.CombinedOutput()
	var exitError *exec.ExitError
	require.ErrorAs(t, err, &exitError)
	require.Equal(t, exitUsage, exitError.ExitCode(), string(stderr))
	require.Contains(t, string(stderr), "Usage: periwinkle <command> [flags] [args]")
}

func TestImplicitRootLostDirectory(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)
	require.NoError(t, os.Remove(dir))
	if _, err := os.Getwd(); err == nil {
		t.Skip("platform still provides the removed directory")
	}
	root, path, err := implicitRoot("schema.pwk")
	require.Error(t, err)
	require.Empty(t, root)
	require.Empty(t, path)
}
