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

	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/schema"
)

func digestRevision(version uint32, kind schema.TypeExpression, deprecated bool) schema.LineageRevision {
	record := schema.RecordDeclaration{Name: "Ledger", IsRoot: true}
	for index := range 12 {
		record.Fields = append(record.Fields, schema.FieldDeclaration{
			Name:       fmt.Sprintf("F%d", index),
			Type:       kind,
			Deprecated: deprecated,
			Default:    schema.DefaultLiteral{Kind: schema.DefaultUint, UintValue: 1},
		})
	}
	return schema.LineageRevision{Version: version, Schema: &schema.Schema{Name: "ledger", Package: "ledger", Records: []schema.RecordDeclaration{record}}}
}

func TestLineageDigestChecksStopAtTheLimit(t *testing.T) {
	t.Parallel()
	revisions := []schema.LineageRevision{
		digestRevision(1, schema.TypeExpression{Kind: schema.TypeScalar, Scalar: schema.ScalarU32}, true),
		digestRevision(2, schema.TypeExpression{Kind: schema.TypeString}, true),
	}
	unbounded, err := checkLineageDigests(t.Context(), revisions, nil, 1000)
	require.NoError(t, err)
	require.Len(t, unbounded, 36, "12 shape changes plus 12 deprecated defaults in each revision")

	const limit = 3
	earlier := []schema.Diagnostic{{Code: schema.CodeLineageInvalid}}
	bounded, err := checkLineageDigests(t.Context(), revisions, earlier, limit)
	require.NoError(t, err)
	require.Len(t, bounded, limit+1, "the checks stop once the caller would discard further findings")
	require.Equal(t, schema.CodeLineageInvalid, bounded[0].Code)

	identity, err := checkLineageDigestIdentity(t.Context(), revisions, nil, limit)
	require.NoError(t, err)
	require.Len(t, identity, limit+1)
}

func TestLineageDigestChecksStopWhenCancelled(t *testing.T) {
	t.Parallel()
	cause := errors.New("lineage abandoned")
	ctx, cancel := context.WithCancelCause(t.Context())
	cancel(cause)
	revisions := []schema.LineageRevision{digestRevision(1, schema.TypeExpression{Kind: schema.TypeBytes}, true)}
	_, err := checkLineageDigests(ctx, revisions, nil, 1000)
	require.ErrorIs(t, err, cause)
	_, err = checkLineageDigestIdentity(ctx, revisions, nil, 1000)
	require.ErrorIs(t, err, cause)
}
