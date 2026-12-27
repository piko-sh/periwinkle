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
	"fmt"
	"testing"

	"github.com/stretchr/testify/require"
	"piko.sh/periwinkle"
	"piko.sh/periwinkle/wire"
)

func TestInspectEmptyArrays(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		kind string
		flat int
	}{{"[1]Empty", 1}, {"[16]Empty", 16}, {"[65536]Empty", 0}, {"[16][16]Empty", 0}, {"[128][128]Empty", 0}} {
		sample := fmt.Sprintf("package zero_pwk\n\nschema zero\n\ntype Empty struct {\n}\n\n@root\ntype Page record {\n ID uint64\n Lots %s\n}\n", tc.kind)
		parsed, err := periwinkle.Parse([]byte(sample))
		require.NoError(t, err)
		sections := parsed.Sections()
		require.Len(t, sections, 1)
		r := sections[0]
		require.Equal(t, uint32(8), r.Stride)
		descriptor := wire.SectionDescriptor{ID: r.ID, Kind: wire.SectionKindRecordTable, RecordStride: r.Stride, RecordCount: 1, ByteLength: r.Stride}
		frame, err := assembleInspectFrame(parsed, []wire.SectionDescriptor{descriptor}, [][]byte{make([]byte, r.Stride)})
		require.NoError(t, err)
		before := bytes.Clone(frame)
		out, err := periwinkle.InspectJSON(parsed, frame, nil, 256)
		require.Equal(t, before, frame)
		if tc.flat == 0 {
			require.ErrorIs(t, err, wire.ErrLimitExceeded)
			require.Nil(t, out)
			continue
		}
		require.NoError(t, err)
		require.Equal(t, tc.flat, bytes.Count(out, []byte("{}")))
		exact, err := periwinkle.InspectJSON(parsed, frame, nil, len(out))
		require.NoError(t, err)
		require.Equal(t, out, exact)
		over, err := periwinkle.InspectJSON(parsed, frame, nil, len(out)-1)
		require.ErrorIs(t, err, wire.ErrLimitExceeded)
		require.Nil(t, over)
	}
}
