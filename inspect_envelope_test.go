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

package periwinkle_test

import (
	"bytes"
	"errors"
	"math"
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/periwinkle"
	"piko.sh/periwinkle/wire"
)

//rocq:ensures result.0 claim=P-INSPECT-JSON
//rocq:ensures result.1 claim=P-INSPECT-JSON
//rocq:ensures result.2 claim=P-INSPECT-JSON
func probeInspectEnvelope(prefix []byte, mode uint8, damaged bool) (bool, bool, bool) {
	parsed, err := periwinkle.Parse([]byte(readingSchemaSource))
	if err != nil {
		return false, false, false
	}
	frame, err := readingFrame(parsed)
	if err != nil {
		return false, false, false
	}
	want, err := periwinkle.InspectJSON(parsed, frame, nil, 0)
	if err != nil || len(want) < 2 {
		return false, false, false
	}
	capBytes := []int{1, len(want) - 1, len(want), len(want) + 1, 0, -1, math.MaxInt}[int(mode)%7]
	if damaged {
		frame[0] ^= 0x40
	}
	before := bytes.Clone(frame)
	prefix = prefix[:min(len(prefix), 64)]
	dst := make([]byte, len(prefix), len(prefix)+len(want)+8)
	copy(dst, prefix)
	out, err := periwinkle.AppendInspectJSON(dst, parsed, frame, nil, capBytes, nil)
	untouched := bytes.Equal(frame, before) && bytes.Equal(dst, prefix)
	if damaged {
		return err != nil, out == nil, untouched
	}
	if capBytes > 0 && capBytes < len(want) {
		return errors.Is(err, wire.ErrLimitExceeded), out == nil, untouched
	}
	exact := bytes.HasPrefix(out, prefix) && bytes.Equal(out[len(prefix):], want)
	return err == nil, exact, untouched
}

func TestInspectEnvelopeBounds(t *testing.T) {
	t.Parallel()
	for _, n := range []int{0, 1, 7, 32, 63, 64, 65, 512} {
		prefix := bytes.Repeat([]byte{0xa4}, n)
		for mode := range uint8(7) {
			for _, bad := range []bool{false, true} {
				accepted, exact, unchanged := probeInspectEnvelope(prefix, mode, bad)
				require.True(t, accepted && exact && unchanged, "prefix %d cap case %d damaged %t status %t exact %t untouched %t", n, mode, bad, accepted, exact, unchanged)
			}
		}
	}
}

func TestInspectWarmAppend(t *testing.T) {
	parsed, err := periwinkle.Parse([]byte(readingSchemaSource))
	require.NoError(t, err)
	frame := buildReadingFrame(t, parsed)
	limits := wire.DefaultVerifyLimits()
	raw := wire.VerifyLimits{}
	for _, l := range []*wire.VerifyLimits{nil, &limits, &raw} {
		for _, options := range [][]periwinkle.InspectOption{nil, {nil}, {nil, nil, periwinkle.WithInspectSalt(nil), nil}} {
			dst := make([]byte, 0, 512)
			var got []byte
			allocs := testing.AllocsPerRun(256, func() { got, err = periwinkle.AppendInspectJSON(dst, parsed, frame, l, 0, options...) })
			require.NoError(t, err)
			require.NotEmpty(t, got)
			if len(options) < 2 {
				require.Zero(t, allocs)
			} else {
				require.LessOrEqual(t, allocs, float64(1))
			}
		}
	}
}

func TestInspectSchemaOwnership(t *testing.T) {
	t.Parallel()
	parsed, err := periwinkle.Parse([]byte(readingSchemaSource))
	require.NoError(t, err)
	frame := buildReadingFrame(t, parsed)
	want, err := periwinkle.InspectJSON(parsed, frame, nil, 0)
	require.NoError(t, err)
	js, err := parsed.JSONSchema()
	require.NoError(t, err)
	require.NotEmpty(t, js.Records)
	require.NotEmpty(t, js.Records[0].Fields)
	key := js.Records[0].Fields[0].Name
	js.Records[0].Fields[0].Name = "changed"
	js.Records[0].Fields[0].Offset = math.MaxUint32
	js.Records[0].Fields = nil
	fresh, err := parsed.JSONSchema()
	require.NoError(t, err)
	require.NotEmpty(t, fresh.Records[0].Fields)
	require.Equal(t, key, fresh.Records[0].Fields[0].Name)
	got, err := periwinkle.InspectJSON(parsed, frame, nil, 0)
	require.NoError(t, err)
	require.Equal(t, want, got)
}
