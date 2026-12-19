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

package periwinkle_test

import (
	"os"
	"path/filepath"
	"syscall"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle"
)

func TestNewRootLoaderRejectsNamedPipeWithoutBlocking(t *testing.T) {
	t.Parallel()

	rootDirectory := t.TempDir()
	require.NoError(t, syscall.Mkfifo(filepath.Join(rootDirectory, "pipe.pwk"), 0o600))
	root, err := os.OpenRoot(rootDirectory)
	require.NoError(t, err)
	t.Cleanup(func() { _ = root.Close() })

	result := make(chan error, 1)
	go func() {
		_, loadErr := periwinkle.NewRootLoader(root).LoadSchema(t.Context(), "pipe.pwk")
		result <- loadErr
	}()
	select {
	case loadErr := <-result:
		require.Error(t, loadErr)
		assert.Contains(t, loadErr.Error(), "not a regular file")
	case <-time.After(5 * time.Second):
		t.Fatal("LoadSchema blocked on a named pipe")
	}
}
