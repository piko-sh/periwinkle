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

//go:build !race

package bench

import (
	"bytes"
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/tests/bench/internal/pwkmessage"
	"piko.sh/periwinkle/wire"
)

func TestFreshAllocations(t *testing.T) {
	for _, workload := range periwinkleReuseCases() {
		t.Run(workload.name, workload.freshAllocations)
	}
}

func TestBatchAdapterAllocations(t *testing.T) {
	maxDecode := 2.0
	if wire.SafeBuild {
		maxDecode = 3
	}
	for _, test := range []struct {
		name      string
		batch     eventBatch
		maxEncode float64
	}{
		{"Repeated", sampleBatch(), 1},
		{"Distinct", sampleDistinctBatch(), 2},
	} {
		t.Run(test.name, func(t *testing.T) {
			var frame []byte
			var err error
			checkAllocs(t, "Encode", test.maxEncode, func() {
				frame, err = encodePWKBatch(test.batch)
				require.NoError(t, err)
			})
			checkAllocs(t, "Decode", maxDecode, func() {
				_, err := decodePWKBatch(frame)
				require.NoError(t, err)
			})
		})
	}
}

func TestAttachmentGrowthAllocations(t *testing.T) {
	inputs := growingAttachments()
	checkAllocs(t, "GrowingAttachments", 4, func() {
		var frame []byte
		var decoder pwkmessage.AttachmentDecoder
		var got pwkmessage.Attachment
		for i := range inputs {
			var err error
			frame, err = pwkmessage.EncodeAttachment(frame[:0], &inputs[i])
			require.NoError(t, err)
			view, err := pwkmessage.OpenAttachment(frame, &verifyLimits)
			require.NoError(t, err)
			view.DecodeInto(&got, &decoder)
			clear(frame)
			require.True(t, cap(got.Data) == len(got.Data) && bytes.Equal(got.Data, inputs[i].Data),
				"attachment changed data or exposed spare capacity")
		}
	})
}
