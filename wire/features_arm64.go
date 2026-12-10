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

//go:build !safe && !purego && !race && !asan && !msan && arm64

package wire

import (
	"os"
	"strings"
)

var (
	// useNEON enables arm64 vector checks unless the GODEBUG environment variable disables
	// them.
	useNEON = neonEnabled(os.Getenv("GODEBUG"))
)

// neonEnabled checks the CPU overrides for arm64's standard vector instructions.
//
// Takes settings (string) which contains comma-separated GODEBUG settings.
//
// Returns bool which reports whether the verifier can use NEON.
func neonEnabled(settings string) bool {
	for setting := range strings.SplitSeq(settings, ",") {
		switch setting {
		case "cpu.all=off", "cpu.asimd=off", "cpu.neon=off":
			return false
		}
	}
	return true
}
