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

//go:build !safe

package wire

import (
	"encoding/binary"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestVectorBytes(t *testing.T) {
	values := []uint32{1, 2, 3}
	data := vectorBytes(values[1:2])
	require.Len(t, data, 4)
	require.Equal(t, len(data), cap(data))
	binary.NativeEndian.PutUint32(data, 0x10203040)
	require.Equal(t, []uint32{1, 0x10203040, 3}, values)
	require.Zero(t, cap(vectorBytes(values[:0])))
	require.Nil(t, vectorBytes[uint32](nil))
}
