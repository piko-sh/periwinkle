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

package compatibility

import (
	"context"
	"errors"
	"fmt"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func structLadder(count int, leaf schema.TypeExpression) *schema.Schema {
	definition := &schema.Schema{Name: "ladder", Package: "ladder"}
	for index := range count {
		next := schema.TypeExpression{Kind: schema.TypeNamed, Name: fmt.Sprintf("S%d", index+1)}
		if index == count-1 {
			next = leaf
		}
		definition.Structs = append(definition.Structs, schema.StructDeclaration{
			Name:   fmt.Sprintf("S%d", index),
			Fields: []schema.StructField{{Name: "Left", Type: next}, {Name: "Right", Type: next}},
		})
	}
	return definition
}

func TestZeroValueReadableVisitsEachStructOnce(t *testing.T) {
	t.Parallel()
	const depth = 200
	root := schema.TypeExpression{Kind: schema.TypeNamed, Name: "S0"}
	readable := structLadder(depth, schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU32})

	finished := make(chan bool, 1)
	go func() {
		var walk comparison
		finished <- walk.zeroValueReadable(t.Context(), readable, &root, 0) && len(walk.zeroReadable) == depth
	}()
	select {
	case ok := <-finished:
		require.True(t, ok, "every struct must be cached once and the ladder must stay readable")
	case <-time.After(10 * time.Second):
		require.FailNow(t, "the walk repeats shared structs instead of caching them")
	}

	unreadable := structLadder(depth, schema.TypeExpression{Kind: schema.TypeNamed, Name: "Closed"})
	unreadable.Enums = []schema.EnumDeclaration{{Name: "Closed", Underlying: schema.ScalarU8, Values: []schema.EnumValue{{Name: "One", Value: 1}}}}
	var walk comparison
	require.False(t, walk.zeroValueReadable(t.Context(), unreadable, &root, 0))
	require.False(t, walk.zeroValueReadable(t.Context(), unreadable, &root, 0), "the cached answer must match")
}

func TestZeroValueReadableStopsWhenCancelled(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancelCause(t.Context())
	cancel(errors.New("abandoned"))
	root := schema.TypeExpression{Kind: schema.TypeNamed, Name: "S0"}
	var walk comparison
	require.True(t, walk.zeroValueReadable(ctx, structLadder(8, schema.TypeExpression{Kind: schema.TypeBytes}), &root, 0))
	require.Empty(t, walk.zeroReadable, "a cancelled walk must not cache partial answers")
}

func TestStoppedResultsReportTheCause(t *testing.T) {
	t.Parallel()
	cause := errors.New("resolver gave up")
	issues := stoppedIssues(cause)
	require.Len(t, issues, 1)
	require.Equal(t, schema.CodeLimit, issues[0].Code)
	require.Equal(t, "check stopped before completion: resolver gave up", issues[0].Message)

	diagnostics := stoppedDiagnostics(cause)
	require.Len(t, diagnostics, 1)
	require.Equal(t, schema.CodeLimit, diagnostics[0].Code)
	require.Equal(t, schema.SeverityError, diagnostics[0].Severity)
	require.Contains(t, diagnostics[0].Message, cause.Error())
}
