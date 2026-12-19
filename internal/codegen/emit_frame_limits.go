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

package codegen

import (
	"go/token"
)

// emitFrameMaxBytesCheck rejects a laid-out frame larger than the encode limits before
// the output buffer is allocated.
//
// Explicit Limits apply when MaxBytes is set. With verify_on_encode_default and no
// Limits, the frame is checked against wire.DefaultMaxBytes.
func (e *emitter) emitFrameMaxBytesCheck() {
	if !e.scope.surface.verifyOnEncode() {
		return
	}
	limits := selector(optionsID, symbolLimitsField)
	maxBytes := selector(limits, "MaxBytes")
	e.add(returnIf(
		binaryExpression(
			binaryExpression(binaryExpression(limits, token.NEQ, nilID), token.LAND, binaryExpression(maxBytes, token.NEQ, integer(0))),
			token.LAND, binaryExpression(totalLengthID, token.GTR, maxBytes),
		),
		nilID, wireErrLimitExceeded,
	))
	if e.scope.surface.verifyOnEncodeDefault {
		e.add(returnIf(
			binaryExpression(binaryExpression(limits, token.EQL, nilID), token.LAND, binaryExpression(totalLengthID, token.GTR, selector(wireID, "DefaultMaxBytes"))),
			nilID, wireErrLimitExceeded,
		))
	}
}
