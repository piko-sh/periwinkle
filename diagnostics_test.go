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

package periwinkle

import (
	"context"
	"errors"
	"fmt"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func TestDiagnosticStringOmitsUnknownPositions(t *testing.T) {
	t.Parallel()
	for _, testCase := range []struct {
		name       string
		want       string
		diagnostic Diagnostic
	}{
		{name: "file line column", want: "a.pwk:3:7: [P004] unknown", diagnostic: Diagnostic{File: "a.pwk", Line: 3, Column: 7, Code: "P004", Message: "unknown"}},
		{name: "file line", want: "a.pwk:3: [P004] unknown", diagnostic: Diagnostic{File: "a.pwk", Line: 3, Code: "P004", Message: "unknown"}},
		{name: "file", want: "a.pwk: [P004] unknown", diagnostic: Diagnostic{File: "a.pwk", Code: "P004", Message: "unknown"}},
		{name: "file column only", want: "a.pwk: [P004] unknown", diagnostic: Diagnostic{File: "a.pwk", Column: 7, Code: "P004", Message: "unknown"}},
		{name: "line column", want: "3:7: [P004] unknown", diagnostic: Diagnostic{Line: 3, Column: 7, Code: "P004", Message: "unknown"}},
		{name: "line", want: "3: [P004] unknown", diagnostic: Diagnostic{Line: 3, Code: "P004", Message: "unknown"}},
		{name: "none", want: "[P004] unknown", diagnostic: Diagnostic{Code: "P004", Message: "unknown"}},
	} {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			assert.Equal(t, testCase.want, testCase.diagnostic.String())
		})
	}
}

func TestFailureCodeSeparatesMissingInputFromStoppedChecks(t *testing.T) {
	t.Parallel()
	for _, testCase := range []struct {
		err  error
		want string
	}{
		{err: ErrNilSchema, want: schema.CodeNilSchema},
		{err: fmt.Errorf("vet schema: %w", ErrNilSchema), want: schema.CodeNilSchema},
		{err: ErrNilLineage, want: schema.CodeNilSchema},
		{err: ErrEmptyLineage, want: schema.CodeNilSchema},
		{err: context.Canceled, want: schema.CodeLimit},
		{err: fmt.Errorf("check compatibility: %w", context.DeadlineExceeded), want: schema.CodeLimit},
		{err: errors.New("unexpected"), want: schema.CodeLimit},
	} {
		assert.Equalf(t, testCase.want, failureCode(testCase.err, schema.CodeNilSchema), "%v", testCase.err)
	}

	diagnostic := failureDiagnostic(context.Canceled, schema.CodeLineageInvalid)
	require.Equal(t, schema.CodeLimit, diagnostic.Code)
	require.Equal(t, SeverityError, diagnostic.Severity)
	require.Equal(t, context.Canceled.Error(), diagnostic.Message)
	require.Equal(t, schema.CodeLineageInvalid, failureDiagnostic(ErrNilLineage, schema.CodeLineageInvalid).Code)
}
