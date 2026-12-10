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

//go:build safe || purego || race || asan || msan || (!amd64 && !arm64)

package zstd

// deltaEncodeSIMD leaves the column untouched so the caller uses Go.
//
// Returns bool which is always false.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func deltaEncodeSIMD(_ []byte) bool {
	return false
}

// deltaDecodeSIMD leaves the column untouched so the caller uses Go.
//
// Returns bool which is always false.
//
//rocq:allocates 0 claim=P-ZSTD-SIMD
func deltaDecodeSIMD(_ []byte) bool {
	return false
}
