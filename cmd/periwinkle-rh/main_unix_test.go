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
	"context"
	"os"
	"os/exec"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
)

const (
	signalHelperVariable = "PERIWINKLE_RH_SIGNAL_HELPER"
	signalHelperFailed   = 3
	signalRetries        = 3000
	signalRetryInterval  = 10 * time.Millisecond
)

func TestSecondSignalEndsProcessAtOnce(t *testing.T) {
	if os.Getenv(signalHelperVariable) != "" {
		runSignalHelper(t.Context())
		return
	}
	command := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestSecondSignalEndsProcessAtOnce$")
	command.Env = append(os.Environ(), signalHelperVariable+"=1")

	err := command.Run()

	var exitErr *exec.ExitError
	require.ErrorAs(t, err, &exitErr)
	status, ok := exitErr.Sys().(syscall.WaitStatus)
	require.True(t, ok)
	require.True(t, status.Signaled(), "helper exited with status %d", status.ExitStatus())
	require.Equal(t, syscall.SIGTERM, status.Signal())
}

func runSignalHelper(ctx context.Context) {
	ctx, stop := notifyInterrupt(ctx)
	defer stop()
	if err := syscall.Kill(os.Getpid(), syscall.SIGTERM); err != nil {
		os.Exit(signalHelperFailed)
	}
	<-ctx.Done()
	if cause := context.Cause(ctx); cause == nil || !strings.Contains(cause.Error(), "signal received") {
		os.Exit(signalHelperFailed)
	}
	for range signalRetries {
		if err := syscall.Kill(os.Getpid(), syscall.SIGTERM); err != nil {
			os.Exit(signalHelperFailed)
		}
		time.Sleep(signalRetryInterval)
	}
	os.Exit(signalHelperFailed)
}
