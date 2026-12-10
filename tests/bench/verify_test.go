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

package bench

import (
	"testing"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/tests/bench/internal/pwkmessage"
	"piko.sh/periwinkle/wire"
)

var (
	strictLimits      = wire.DefaultVerifyLimits(wire.WithStrictCanonical())
	checksumLimits    = wire.DefaultVerifyLimits(wire.WithRequireChecksum(true))
	verificationModes = []struct {
		name   string
		limits wire.VerifyLimits
	}{
		{"Compatible", verifyLimits},
		{"Strict", strictLimits},
		{"CRC32C", checksumLimits},
	}
)

func TestVerification(t *testing.T) {
	message := pwkAttachment(sampleAttachment())
	plain, err := pwkmessage.EncodeAttachment(nil, &message)
	require.NoError(t, err)
	require.NoError(t, pwkmessage.VerifyAttachment(plain, &strictLimits))
	require.ErrorIs(t, pwkmessage.VerifyAttachment(plain, &checksumLimits), wire.ErrNonCanonical, "missing checksum")
	sealed, err := pwkmessage.EncodeAttachment(nil, &message, wire.WithChecksum(true))
	require.NoError(t, err)
	require.NoError(t, pwkmessage.VerifyAttachment(sealed, &checksumLimits))
	sealed[len(sealed)/2] ^= 1
	require.ErrorIs(t, pwkmessage.VerifyAttachment(sealed, &checksumLimits), wire.ErrChecksumMismatch, "changed payload")
}

func BenchmarkVerification(b *testing.B) {
	for _, workload := range periwinkleReuseCases() {
		b.Run(workload.name, workload.verify)
	}
}

func benchmarkVerify[T any](b *testing.B, value T,
	encode func([]byte, *T, ...wire.EncodeOption) ([]byte, error),
	verify func([]byte, *wire.VerifyLimits) error,
) {
	b.Helper()
	for _, mode := range verificationModes {
		b.Run(mode.name, func(b *testing.B) {
			limits := mode.limits
			frame, err := encode(nil, &value, wire.WithChecksum(limits.RequireChecksum))
			require.NoError(b, err)
			if limits.Mode == wire.VerifyStrictCanonical {
				header, err := wire.ParseHeader(frame)
				require.NoError(b, err)
				limits.StrictCompactRoot = header.Flags&wire.FlagCompactRoot != 0
			}
			b.ReportAllocs()
			for b.Loop() {
				if err := verify(frame, &limits); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
