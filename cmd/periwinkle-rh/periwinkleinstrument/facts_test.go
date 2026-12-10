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

package periwinkleinstrument

import (
	"bytes"
	"context"
	"errors"
	"io/fs"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/safedisk"
	"rocqhopper.sh/rocqhopper/kit/fact"
)

func TestReadWireLayoutRevision(t *testing.T) {
	t.Parallel()
	root, err := OpenDirectory(t.TempDir(), safedisk.ModeReadWrite)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, root.Close()) })
	const filename = "wire-layout.json"
	_, _, err = ReadWireLayoutRevision(root, filename)
	require.ErrorIs(t, err, fs.ErrNotExist)
	require.NoError(t, root.WriteFile(filename, []byte("{}"), 0o600))
	_, _, err = ReadWireLayoutRevision(root, filename)
	require.Error(t, err)
	for _, revision := range []string{"", "  ", strings.Repeat("ø", maxMetadataBytes/2+1)} {
		encoded, err := EncodeWireLayoutFact(&WireLayoutFact{Schema: wireLayoutFactSchema, Reviewed: revision})
		require.NoError(t, err)
		require.NoError(t, root.WriteFile(filename, encoded, 0o600))
		_, _, err = ReadWireLayoutRevision(root, filename)
		require.ErrorIs(t, err, ErrInvalidRevision)
	}
	const label = "reviewed fixture"
	encoded, err := EncodeWireLayoutFact(&WireLayoutFact{Schema: wireLayoutFactSchema, Reviewed: label})
	require.NoError(t, err)
	require.NoError(t, root.WriteFile(filename, encoded, 0o600))
	revision, raw, err := ReadWireLayoutRevision(root, filename)
	require.NoError(t, err)
	require.Equal(t, label, revision)
	require.Equal(t, encoded, raw)
}

func TestFactDecoding(t *testing.T) {
	t.Parallel()
	baseline, err := decodeWireLayoutFact(nil)
	require.NoError(t, err)
	require.Nil(t, baseline)
	for _, invalid := range [][]byte{
		opaqueFactBytes(map[string]fact.Resolved{"test": {}}, "test"),
		[]byte("null"),
		[]byte("{} {}"),
		[]byte(`{"schema":"wrong"}`),
		[]byte(`{"schema":"` + wireLayoutFactSchema + `","unexpected":true}`),
		{0xff},
	} {
		_, err = decodeWireLayoutFact(invalid)
		require.Error(t, err)
	}
	_, err = decodeWireLayoutFact(bytes.Repeat([]byte{' '}, MaxFactBytes+1))
	require.ErrorIs(t, err, errBudget)
}

func TestRecordBaselinesStopsOnCancellation(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancelCause(t.Context())
	reason := errors.New("stop recording")
	cancel(reason)
	_, err := RecordBaselines(ctx, t.TempDir(), "", "")
	require.ErrorIs(t, err, reason)
}

func TestRecordBaselinesNeedsRevision(t *testing.T) {
	t.Parallel()
	_, err := RecordBaselines(t.Context(), minimalTree(t), "", "")
	require.ErrorIs(t, err, ErrRevisionUnavailable)
	require.ErrorContains(t, err, "reviewed revision")
}
