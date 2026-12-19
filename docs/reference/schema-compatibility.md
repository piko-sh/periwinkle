# Schema compatibility and lineages

Compatible schema revisions share a compatibility ID. An exact schema
fingerprint changes with the canonical schema layout. See the
[identity explanation](../explanation/schema-identity.md) for the difference,
and [Change a published schema](../how-to/change-a-schema.md) for the procedure.

## Compatible layout changes

Keep the original field order and types when you extend a record. A change such
as replacing an integer with a record needs a new revision.

Use `@deprecated` to retire a field while preserving compatibility (`P087`). Writers
leave the field as zero bytes, so older readers must accept zero there. Required
record references and unions, closed enums without a zero member, and structs or
arrays containing any of these cannot be deprecated (`P092`). A record reference
added to an existing record must be optional because older frames have no record
for it. Deprecated fields still count towards the recursive groups and record order.

Compatible schemas must preserve the order in which readers claim owned records.
The compatibility check reports `P093` if a record enters or leaves a `@tree` or
`@dag` group, or if two owners of records in the same table swap order.

For example, suppose `X` and `Y` both hold `[]C` and readers check `X` first.
Adding `[]X` to `Y` makes `Y` an owner of `X`, so readers must now check `Y`
first. The change requires a new lineage revision.

Changing `@sorted_by(Field)` breaks compatibility. On a record this yields
`P086`, and on an inline struct it yields `P082`.

You can add `value` fields in a later epoch without breaking older frames.
The hidden `_Value` and `_ValueMapEntry` sections get section IDs after
all epoch 0 sections, so existing section IDs do not move.

### Shared records inside a recursive tree

A `@shared` record cannot be part of a recursive `@tree` group (`P040`).
Mark the group `@dag` instead. A `@tree` keeps one owner for every record,
so a tree verifies in one pass. It needs no DAG tracking, shared reference
maps or expanded path budgets.

## Lineages

For breaking changes, put consecutive revisions in one directory as `v1_init.pwk`,
`v2_money_retype.pwk`, `v3.pwk` and so on. Standalone validation accepts a
consecutive range starting at a later version. A comparison against a deployed
lineage rejects a proposed directory that drops any deployed revision. Keep
the schema and root record names the same across revisions. Use a common
package name or set `--pkg`. `vet`, `compatibility` and `generate` all accept
`--pkg` for a lineage, and in Go `VetLineage` and `GenerateLineage` both take
`WithPackageOverride`. Each revision needs a distinct compatibility identifier and fingerprint.

A lineage can declare one root or several. With several roots, the generated
package has dispatch, match, upcast, inspect and digest functions for each
root. A later revision cannot drop or rename a root from an earlier revision
(`P062`). It can add roots. When a lineage moves from one root to several,
the generated lineage API changes its prefix from the root name to the
schema name, for example from `EventRevision` to `TelemetryRevision`. Vet
reports this as a warning (`P067`), because code that calls the old names
must change.

The generated package exposes revision-specific types and aliases for the latest
revision. `Detect<Root>Revision` checks the header and applies the checksum
policy before matching the schema identity. It can identify the revision
without validating the records.
`Match<Root>` verifies the frame and passes a borrowed view to the matching handler.
To read older records as the latest type, implement `<Root>Upcaster` and call
`Decode<Root>WithUpcaster`. `Open<Root>WithUpcaster` re-encodes a record when
it upgrades it to supply a view. A multi-revision package requires a non-nil
upcaster for both calls, including when the input already uses the latest
revision.

See [frame ownership](frame-apis.md) for the lifetime of borrowed views.

For a worked example using the generated upcaster, see
[Read a lineage and upcast older frames](../how-to/read-a-lineage.md).
