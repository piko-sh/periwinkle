# Schema language

A `.pwk` file declares the types and roots for one generated package. See
[schema limits](resource-limits.md#schema-parsing) for budgets and
[diagnostic codes](diagnostics.md) for parser and validation findings.

## Define a schema

```pwk
package replay

schema snapshot

@open
type Status enum uint8 {
    Started  = 0
    Complete = 1
}

@root
type Snapshot record {
    RunID   string
    State   Status = Started
    Comment ?string @nullable
    Region  string  @since(1)
}
```

A schema file starts with `package` and `schema` declarations on separate
lines. Optional `import` declarations come next, then an optional `emit`
block. Declare at least one `@root` record. Add fields on separate lines.
Scalars are `bool`, `int8`, `int16`, `int32`, `int64`, `uint8`, `uint16`,
`uint32`, `uint64`, `float32` and `float64`. `byte` is an alias for `uint8`.
Fields can also use `string`, `[]byte`, `value`, fixed arrays, slices,
`map[string]V` or named types.

- Use `value` for [dynamic data](frame-apis.md#dynamic-values). A `value`
  holds `null`, `bool`, `int64`, `uint64`, `float64`, `string`, `[]byte`, a time
  with its zone offset, a list or a map with sorted string keys. Go structs
  store a `wire.Value`. Views return a `wire.ValueView` that reads the frame
  bytes without copying. Use `value` in record fields, optional fields
  (`?value`), slices (`[]value`), map values (`map[string]value`) and union
  variants. Inline structs cannot hold a `value`. A schema that does not
  use `value` gets no dynamic value sections or helpers. The name `value`
  is reserved, so no declaration can use it (`P013`).
- Use an `enum` for named integers, a `struct` for inline data and a `union` for
  alternative payloads. Mark an enum `@open` to let compatible readers accept
  values from newer revisions. See [Verification](frame-apis.md#verification) for how
  strict readers and encoders handle unknown values.
- Prefix optional types with `?`. Use `?string` with `@nullable` to distinguish a
  missing string from an empty one.
- Use `@tree` or `@dag` for recursive records. Use `@shared` to preserve repeated
  references to the same record. A reference to a `@tree` record from a record in
  the same recursion is a child in the tree, whether it is a field, a slice element,
  a union arm or a map value. A reference from any other record, union arms and map
  values included, starts a separate tree. A recursive reference needs a way out, such as
  `?Node` or `[]Node`, because a record whose required references never end has no
  value to encode (`P047`).
- Use `@sorted_by(Field)` on a `record` or inline `struct` for sequences
  searched by key. The encoder sorts each sequence and rejects duplicate
  keys. The key field must be an integer, a string or an enum.
- Add fields with `@since(N)` using a new epoch number. In this example,
  a reader can open a frame written before `Region` was added. The missing field
  reads as the empty string.
- Use `@field_id(N)` to pin a field's [logical digest ID](pwkd1.md#identity).
  Use `@renamed_from(Old)` to record the previous name.
  Neither attribute changes the wire layout or fingerprint.
- Write integers in decimal without leading zeros or in hexadecimal with a `0x`
  prefix. A literal such as `010` yields `P017`. `periwinkle fmt` writes every
  integer in decimal. Keep a minus sign on the same line as its number.
- Save schema files as UTF-8 without a byte order mark, with LF or CRLF line
  endings. A byte order mark or a carriage return on its own yields `P015`.
- Names become Go identifiers. Each enum member becomes a constant named after the
  enum followed by the member. A Go keyword, a predeclared name or an imported
  package name produced this way yields `P013`. A name produced from the schema
  that starts with `pwk` yields `P012`, because generated code keeps that prefix
  for its own declarations. Roots whose names differ only in the case of the first
  letter, such as `rec` and `Rec`, yield `P013`.
- Start a root's name with a capital letter when other packages encode or open its
  frames. A lowercase root still gets exported entry points, but only the generated
  package can name its type.

## Attributes at a glance

| Attribute | Applies to | Effect |
| --- | --- | --- |
| `@root` | Record | Makes the record an entry point for a frame. |
| `@id(N)` | Record | Reserves an explicit section ID from 2 to 65,534. |
| `@tree`, `@dag`, `@shared` | Record | Selects graph ownership and sharing rules. |
| `@sorted_by(Field)` | Record or struct | Makes sequences of the record or inline struct searchable by the named field. |
| `@open` | Enum | Accepts unknown member numbers during compatible verification. |
| `@since(N)` | Field or secondary root | Introduces a field or root in a later layout epoch. |
| `@deprecated` | Field | Retains the layout while retiring the field. See the [compatibility rules](schema-compatibility.md). |
| `@nullable` | `?string` field | Distinguishes an absent string from an empty string. |
| `@raw_ieee754` | Float field | Preserves raw float bits instead of applying float canonicalisation. |
| `@field_id(N)`, `@renamed_from(Old)` | Field | Records stable digest identity or the previous field name. |

A schema can also carry an [`emit` block](generation.md#schema-emit-block)
to choose the generated APIs.

## Imports

Use `import` to add the declarations of another `.pwk` file when the schema
is compiled:

```pwk
package replay

schema snapshot

import "shared/common.pwk"
import audit "shared/audit.pwk"
```

- Import paths start at the import root, not at the importing file, in the
  same way as Go module paths. In Go, the import root is the directory your
  `SchemaLoader` serves. In the [CLI](cli.md) it is `--root`, or the
  directory of the entry schema when `--root` is not set.
- A path must be valid UTF-8, must not start with `/`, and must not hold
  empty, `.` or `..` parts. It must not hold control characters or any of
  `\ : < > " | ? *`. Other paths yield `P071`.
- Paths are compared byte for byte. On a file system that ignores case, or
  through a link, two different paths can load the same file twice. The
  repeated names then yield `P073`.
- Refer to a type from an aliased import as `audit.Event`. A type from an
  import without an alias can be named on its own, such as `Span`.
- A bare name is found in this order. A declaration in the same file wins.
  Otherwise the nearest declaration through imports without an alias wins.
  Two declarations at the same distance make the name ambiguous (`P073`).
  A bare name that no visible file declares yields `P072`.
- Generated Go names stay as declared when they are unique. Otherwise the
  name gets a prefix: the smallest alias used for that file, such as
  `Audit_Event`, or a prefix built from the path, such as `CommonSpan_T`
  for type `T` in `common/span.pwk`.
- The order of `import` lines does not change how names resolve or the
  generated names, so `periwinkle fmt` can sort them.
- `@root` markers in imported files are ignored, so the importing file
  chooses its own roots.
- Only the entry schema can hold an `emit` block. An `emit` block in an
  imported file yields `P074`.
- Import cycles yield `P070`. All import findings are reported when the
  schema is parsed.

See [schema limits](resource-limits.md#schema-parsing) for the import depth,
file count and total byte limits.

## Several roots

A schema can declare several `@root` records, for example a request frame and its
reply, so both share one fingerprint and the records they have in common. The first
declared root is the primary root. No record may reference a root when there is more
than one (`P038`). See [Dispatch frames with several roots](../how-to/dispatch-roots.md) for dispatch.

```pwk
@root
type Batch record {
    Events []Event
}

@root
@since(1)
type Ack record {
    OK bool
}
```

When adding a root to a published schema, give it `@since(N)` with a new epoch to
keep the compatibility identifier unchanged. Only secondary roots can declare a
nonzero record epoch (`P039`). Epoch 0 is the default for every record and field,
and `periwinkle fmt` removes explicit `@since(0)`. Turning an existing record into
a root or removing a root breaks compatibility (`P091`). A schema with several
roots can also change across breaking [lineage](schema-compatibility.md#lineages)
revisions.
