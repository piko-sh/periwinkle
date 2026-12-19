# PWKD1 logical digests

`pwkd1-sha256` hashes a domain and a value projected through a reader's schema.
See [Compare logical digests](../how-to/compare-digests.md) for the generated
entry points in use, and the [published vectors](../../internal/codegen/testdata/digest/vectors.json)
for expected outputs. The [digest package](../../wire/digest/doc.go) documents the Go API.

## Generated entry points

With `--emit-digest`, each root gets `Digest()` for an empty domain and
`DigestTo(*digest.Digester)` for a caller's reusable digester. With views
enabled, the verified view gets `DigestTo` and `Digest<Root>Frame` verifies
and hashes a frame. To use a custom domain, call `Begin(domain)` on the
digester or set `digest.FrameOptions.Domain` for the frame function.
With views disabled, generation supplies the Go value methods only.

A lineage supplies methods on revision-specific types. Its frame entry
point accepts one optional salt and hashes the value through the matching
schema revision. It does not apply an upcaster. A failed frame check or
digest returns a zero digest and an error.

## Encoding

```text
digest   = SHA-256("PWKD" 0x01 "R" uvarint(len(domain)) domain node)
linkhash = SHA-256("PWKD" 0x01 "L" node)
uvarint  = minimal unsigned LEB128
```

| Kind | Node | Payload |
| --- | --- | --- |
| `0x01` | UNIT | No payload. Used for empty variants and absent optional map values. |
| `0x02`, `0x03` | FALSE, TRUE | None |
| `0x04` | UINT | uvarint(n) for n ≥ 0, whatever the integer width |
| `0x05` | NINT | uvarint(−1 − n) for n < 0 |
| `0x06` | FLOAT | Eight big-endian bytes of `wire.CanonicalF64Bits` after widening any `float32` exactly |
| `0x07`, `0x08` | RAW32, RAW64 | Four or eight raw big-endian bytes of an `@raw_ieee754` float |
| `0x09` | STRING | uvarint(length) and UTF-8 bytes |
| `0x0A` | BYTES | uvarint(length) and bytes |
| `0x0B` | LIST | uvarint(count) and count nodes |
| `0x0C` | MAP | uvarint(count), then count pairs of a length-prefixed key and a node, keys strictly increasing bytewise |
| `0x0D` | Reserved | |
| `0x0E` | LINK | The 32-byte `linkhash` of a `@dag` or `@shared` record |
| `0x0F` | RECORD | uvarint(count), then count pairs of uvarint(field ID) and a node, IDs strictly increasing |
| `0x10` | TAGGED | uvarint(union tag) and one node |
| `0x11` | TIME | Unix nanoseconds (8 bytes) followed by the zone offset in seconds east of UTC (4 bytes). Both use big-endian two's complement. |

Each node starts with its one-byte kind. Lengths count bytes. Counts give
the number of elements, entries or fields.

| Schema type | Node | Absent value |
| --- | --- | --- |
| `bool` | FALSE or TRUE | `false` or the default |
| Integers | UINT or NINT | 0 or the default |
| Enum, open or closed | UINT or NINT of the member value. An unknown value of an open enum hashes the same way. | 0 or the default |
| `float32`, `float64` | FLOAT. Negative zero hashes as zero and every NaN as one NaN. | The bits of zero or of the default |
| `@raw_ieee754` float | RAW32 or RAW64, so negative zero and NaN payloads stay distinct | All-zero bits or the default's bits |
| `string` | STRING. Invalid UTF-8 has no digest (`digest.ErrInvalidUTF8`). Strings are not normalised. | `""` |
| `?T` | The node of `T`, even when `T` is zero | Absent |
| `[]byte`, `[N]uint8` | BYTES | Empty, or all zero |
| `[N]T`, `[]T` | LIST in index order | All zero, or empty |
| `[]R` or `[]S` with `@sorted_by(K)` | LIST in key order. Repeated keys have no digest (`digest.ErrDuplicateKey`). | Empty |
| `map[string]V` | MAP in bytewise key order. An absent `?V` value is UNIT. | Empty |
| `value` | The node for the stored kind, including TIME for timestamps. `null` uses UNIT. Integers use UINT for non-negative values and NINT for negative values. MAP keys follow bytewise order. | UNIT (`null`) |
| struct | RECORD of its members by declaration ordinal | Every member absent |
| record | RECORD, inline | Absent only when optional |
| `@dag` or `@shared` record | LINK | Absent only when optional |
| union | TAGGED(tag, payload), with UNIT for a variant without a payload | Absent only when optional |

An inline struct and a record hash alike when their included field IDs and
nodes match.

## Absence

The digest omits a non-optional field when it holds the value a reader would
supply for a missing field. That value is the declared default or, if there
is none, the type's zero value. A field added with `@since` therefore leaves
the digest unchanged until its value differs from that default.

Use `?T` to distinguish absence from an explicit zero. A present optional
field contributes its node even when the value is zero.

## Identity

A digest hashes field IDs, union tags and enum values. It never hashes names.

The default field ID is the zero-based position in epoch order, with fields
in each epoch listed in declaration order. Deprecated fields and fields with
explicit IDs still occupy positions. Adding a later epoch leaves earlier IDs
unchanged even if you insert a new declaration near the top of the record.

Use `@field_id(N)` to preserve an ID when removing or reordering fields in a
lineage. Mark a rename with `@renamed_from(OldName)`. Neither attribute changes
the wire layout or schema fingerprint.

### Never reuse an ID

Keep the same meaning for each field ID, tag and enum value. For example,
if you change a price from pence to cents, assign a new field ID even if
both fields use the same integer type.

- Vet reports `P095` for duplicate field IDs. The compatibility check reports
  the same code when a published field changes ID.
- With digests enabled, lineage checks reject reuse of an ID for a different
  node shape or for a different name without `@renamed_from`. Moving a field
  to a different ID without changing its name produces a warning.
- Digest generation rejects deprecated fields with nonzero defaults
  (`P096`). Writers leave these fields as zero bytes, which older readers
  can interpret as a value different from the default. The check also rejects
  a floating-point default of negative zero.

## Compatibility

Renaming a field, variant or enum member preserves its digest when the ID,
tag or numeric value stays the same. Widening an integer preserves the digest
of a value that both types represent. Changing a sort key can change the
order of the list and hence the digest. Deprecating a field changes the
digest of values that previously included that field.

## Recursion and sharing

`Digest` limits tree and DAG depth to `wire.DefaultMaxDepth`. To change the
limit, use `Digester.SetMaxDepth` before `DigestTo`. The frame function uses
the verification limit. A depth failure during hashing returns
`digest.ErrDepth`, which wraps `wire.ErrLimitExceeded`.

The digest includes each `@tree` record inline. A pointer cycle in a Go tree
reaches the depth limit. The digester hashes each distinct `@dag` or
`@shared` record once and uses its hash for every reference. Sharing a node
and repeating an equal copy give the same digest. A link back to a record
being hashed produces `digest.ErrCycle`.

## Frames from other revisions

An older reader can only hash fields it knows. After verification,
`DigestEventFrame` returns `digest.ErrNewerRevision` if the frame fingerprint
differs from the reader's and a known record table has a larger stride than
the reader expects. This check concerns the width of each record, regardless
of the number of records.

Set `AllowProjection: true` in `digest.FrameOptions` to hash just the fields
that reader can decode. This option leaves verification in force. A view's
`DigestTo` always hashes the fields visible through that view.
