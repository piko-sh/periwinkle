# Generated frame APIs

The examples use a generated `Event` root. See the [wire package GoDoc](../../wire/doc.go)
for schema-independent types and helpers and [generation settings](generation.md)
for which APIs each package includes.

## Entry points

| Entry point | What it checks or does | Result |
| --- | --- | --- |
| `Open<Root>`, `Verify<Root>`, `Verify<Root>Detailed` | Checks the complete frame with the selected schema, policy and limits. | A borrowed view, an error, or detailed first-error information. |
| `Open<Root>Clone` | Checks the header and checksum policy before copying and verifying the frame. | A view backed by the copy. Keep the source unchanged until the call returns. |
| `Open<Root>Header` | Checks the header, directory bounds and root section ID. | A header value. |
| `Open<Root>Section`, `Open<Root>Directory` | Checks framing, schema identity, configured checksum and section directory. | Borrowed partial access. Record contents still need their own checks. |
| `Open<Root>Trusted` | Locates and slices the root record. Requires the exact bytes previously accepted for that root and schema. | A narrow borrowed view. |
| `Open<Root>TrustedFull` | Checks the header, directory, slab offset tables, record references and dynamic values. Skips the checksum, UTF-8 and strict canonical checks. Use it only for bytes your program trusts. | A full borrowed view. |
| `Decode`, `DecodeInto` | Materialises a Go value from a verified view. | Detached storage or reusable storage as described below. |
| `wire.OpenHeader` | Checks header and directory bounds. | A schema-independent header. |
| `wire.OpenDirectory`, `wire.OpenSection` | Also checks the configured checksum and all descriptors. | Borrowed sections without schema-level validation. |

## Ownership

Keep the original buffer unchanged for the lifetime of a borrowed view, including
its child views, iterators, byte slices and pinned strings.

Get a full view from an `Open` function or another view. Methods on a zero full view
can panic.

- `view.Title()` copies the string. `view.TitleBytes()` borrows read-only UTF-8 bytes.
- `view.TitlePinned()` borrows a string, including on `js/wasm` and `wasip1`.
  Builds with `-tags safe` copy the text.
- `view.Payload()` borrows a read-only slice of the frame.
- `view.CloneStringSlab()` copies the string table. Use string references from the same
  frame to read the copy.
- `view.Decode()` builds a detached `Event` for modification or longer storage.

Indexed accessors such as `TagsAt(i)`, `LabelsKeyAt(i)`, `LabelsValueAt(i)` and
`NodeAt(i)` panic with `wire: index out of range` for a negative index or one at or
above the matching `Len()` or count, in default and `-tags safe` builds alike. They
never return another value's data. Check an index that comes from a request against
`Len()` first. Loops over `Len()` and the iterators never trigger the panic.

### Sharing views between goroutines

You can read a view and its child views from several goroutines while the frame stays
alive and unchanged. Copying a view shares the same frame. Give each concurrent
operation its own encoder, decoder, builder and `wire.VerifyScratch`.

### Lookups without allocating

A `@sorted_by` sequence gets `FindItems(key)` and `LowerBoundItems(key)` on its sort
key, and a map gets `FindTags(key)` and `LowerBoundTags(prefix)`. When the key is a
string and the `bytes` accessors are generated, each also gets a variant that takes the
key as a byte slice. Use these methods to search with bytes from a request or file.

- `FindItemsByBytes(key []byte)` and `LowerBoundItemsByBytes(prefix []byte)` on a
  `@sorted_by` sequence.
- `FindTagsByBytes(key []byte)` and `LowerBoundTagsByBytes(prefix []byte)` on a map.
- `FindTagsBytesByBytes(key []byte)` on a map with string values, which also borrows the
  value bytes, next to the existing `FindTagsBytes(key string)`.

These methods avoid allocating a key string. Use `FindTagsBytesByBytes` to borrow a
string map's value without copying it.

## Partial views

`OpenEventSection(buffer, sectionID, &limits)` checks the header, schema identity,
configured checksum and section directory. It returns an `EventSectionView` that
borrows one section. A record accessor such as `EventAt(index)` returns `false`
for an out-of-bounds index. `StringBytesAt` and `BlobBytesAt` check slab references.
Partial string accessors do not check UTF-8, so a string read from a partial view may
hold invalid UTF-8. Use `OpenEvent` to verify record contents, including string
encoding, and strict mode to require canonical form.

Checksum verification reads the whole payload. For a trusted memory-mapped frame,
pass `wire.WithVerifyChecksum(false)` to read only the framing data and the pages
you access. Open the directory once to reuse the checks across sections.

```go
directory, err := OpenEventDirectory(buffer, &limits)
if err != nil {
    return err
}
root, err := directory.Section(RootEventSectionID)
if err != nil {
    return err
}
record, ok := root.EventAt(0)
```

`OpenEventDirectory` runs the same checks as `OpenEventSection`.
`directory.Section(sectionID)` then finds the section in constant time or returns
`wire.ErrInvalidDirectory` if it is missing. You can copy an `EventDirectory`
and read it concurrently while the frame stays alive and unchanged.
Its zero value holds no sections. Use `wire.OpenDirectory` to look up sections
without a schema. It performs the checks of `wire.OpenSection` once, and each
lookup takes logarithmic time.

Partial views offer the same presence tests as full views. For a union field, read
`<Field>Tag` and `<Field>Payload` separately. Check the tag with `Valid` and check a
payload reference with `StringBytesAt`, `BlobBytesAt` or `ReferenceValid` before using it.
Check enum values yourself when you need to know whether they are declared.

## Reading a verified root

Keep the view returned by `OpenEvent` when you can. If you kept only the bytes,
`OpenEventTrusted(buffer)` lets you read `ID()` without verifying the frame again.
The bytes can come from an untrusted sender if `VerifyEvent` or `OpenEvent` has
already accepted that exact frame for the same root and schema. Keep the buffer
unchanged from verification through the last read. Verify again after any change,
including reuse of a pooled buffer.

The trusted opener checks that it can locate and slice the root record. It skips
the checksum, schema identity, resource limits and payload validation. A successful
lookup alone cannot establish that a frame is valid. The view exposes inline
fields, collection lengths and numeric slab references. It never follows them
to other records, strings or blobs.

Use `OpenEventTrustedFull(buffer)` when you need nested views, strings, blobs
or dynamic `value` fields from a trusted frame. Examples are a bundle embedded
at build time, or a frame your program wrote itself. It checks the header,
the section directory and the slab offset tables with
`wire.OpenTrustedDirectory` and `wire.TrustedSlabSlices`. It also runs the
generated record checks, so every reference stays inside the frame. A damaged
frame returns an error instead of making a later accessor panic.
`wire.OpenTrustedDirectory` requires the header's `TotalByteLength` to equal
the buffer length.

`OpenEventTrustedFull` skips the CRC32C, UTF-8 and strict canonical checks.
Do not pass bytes from the network or from disk to it unless `OpenEvent` has
already accepted them.

## Dynamic values

A field, slice, map value or union variant of the built-in `value` type is a
`wire.Value` in Go structs and a `wire.ValueView` on views. A `ValueView`
reads the frame bytes without copying. Use these methods to read it:

- `Kind` reports the type of the value.
- `AsBool`, `AsInt`, `AsUint`, `AsFloat`, `AsString`, `AsStringBytes` and
  `AsBytes` read a single value.
- `ListLen`, `ListAt` and the `List` iterator read a list.
- `MapLen`, `MapKeyAt`, `MapKeyBytesAt`, `MapValueAt`, `FindMapKey`,
  `FindMapKeyBytes` and the `Map` iterator read a map. Keys come in sorted
  order.
- `Decode` copies the value into a `wire.Value`. It stops at
  `ValueTable.MaxDepth`. `DecodeWithLimits` also takes a `MaxDepth` and a
  byte limit for the copied strings, keys and bytes, and returns an error
  when the value is larger.

Verification checks:

- node padding, canonical floats and sorted map keys;
- that every node has one owner and the value has no cycles;
- `MaxDepth`, `MaxSliceLength` and `MaxRecordsTotal`;
- string references and the order of blob references.

Each dynamic value counts its depth from 1, whatever the depth of the record
that holds it. Strict verification also rejects map entries that are shared
or that no map uses. Verification does not allocate for values of up to
2,048 nodes and a depth of up to 256.

## Decoding

`Decode` on a root view decodes the whole frame. `Decode` on a child view decodes
only the data reachable from that child and preserves shared node identity. Both
use bounded stack space even for deep trees and DAGs.

Many references can share one string. Root decoding copies the string table once.
A child `Decode` copies only the strings it reaches, and sharing never makes it copy
more than a small multiple of the string table.

Root decoding shares storage within each section and across strings. Appending
to a decoded slice allocates new storage, so it cannot overwrite a neighbouring
slice. A retained slice, pointer or string can keep a whole section or string
table alive. To keep a small result and release the rest, copy the values you need.
Use `strings.Clone` for strings and copy data reached through references as needed.

Reuse an `EventDecoder` and a destination to reduce allocations across frames.

```go
var decoder EventDecoder
decoder.SetStrings(wire.PinStrings)
var message Event
view.DecodeInto(&message, &decoder)
```

`DecodeInto` overwrites the destination. Passing a nil destination panics.
For a fixed root such as `Reading`, the decoder can be nil. The result needs
no decoder storage and `Reset` does nothing.

Other roots require a non-nil decoder. Passing nil panics. The decoder can
reuse its arrays and the destination's root maps. Keep the result only until
the next `DecodeInto` or `Reset` on that decoder. Give each concurrent decode
its own decoder. `Reset` releases arrays with capacity above 16,384 elements
and preserves the string mode.

`wire.CopyStrings`, the default, keeps strings valid after the decoder or frame
is reused. The decoder keeps an owned copy of the string data and reuses it when
the bytes match. Changing the string mode or calling `Reset` drops the cached copy.
The decoder copies blobs into reusable storage on every call. When the blobs
outgrow the buffer, the decoder can reserve extra space for later frames.
Each decoded blob still has capacity equal to its length.

Only decoders for roots that use strings provide `SetStrings`. With
`wire.PinStrings`, the decoder borrows strings and read-only blobs from the
frame. Keep the frame unchanged while using them. Builds with `-tags safe`
still borrow blobs but copy strings. A root with blobs and no strings always
copies its blobs.

A warm `DecodeInto` can still allocate for maps inside records, union payloads
other than records and optional values of the root record.

## Encoding and reuse

`EncodeEvent(nil, &message)` writes one frame to a new buffer. Pass a byte
slice as the first argument to append a frame to that slice.
When reusing a buffer, keep its spare capacity separate from the input data.

The encoder rejects invalid UTF-8 by default. Use
`wire.WithInvalidUTF8(wire.UTF8Replace)` to replace each run of invalid UTF-8 bytes
in a string with U+FFFD. The encoder still rejects invalid map keys and `@sorted_by` keys
because replacement could reorder or merge entries.

`errors.Is(err, wire.ErrInvalidUTF8)` identifies a rejection. Use `errors.As` to get
the `*wire.InvalidUTF8Error` for the first invalid string the encoder encounters.
`InternIndex` is the string's 1-based position among distinct non-empty strings in
encoder order. `Offset` gives the byte offset of the first invalid byte and `Length`
gives the string's byte length. The error message omits the string contents.

A nil root returns `wire.ErrInvalidValue` without resetting the encoder. For a
non-nil root the encoder resets on return, including on error. After a panic, call
`Reset` or pass a non-nil root to the next encode.

After a failed encode with a non-nil root or a frame above 64 MiB, the encoder
releases scratch slices with room for more than 65,536 elements. The string index
has a separate limit of 131,072 slots.

### Builder storage

The builder has a `New<Type>` method for each type that the generated structs hold
behind a pointer, including the root, and a `Make<Type>s(n)` method for each slice
element type, such as `MakeBytes` for `[]byte` fields, `MakeStrings` for `[]string`,
`MakeNodes` for a `[]Node` and `MakeNodePointers` for the `[]*Node` of a `@dag`
record. Each `Make` method returns a slice with length and capacity `n`. Passing a non-positive count returns an empty,
non-nil slice. You can mix builder values with values allocated elsewhere.

`Encode`, `EncodeWithOptions` and `EncodeWithIdentity` encode like the encoder
methods of the same name and then reset the builder. Values obtained from a builder
are valid until its next encode or `Reset`, even if encoding fails. Copy anything
you need to keep before encoding. Give each concurrent operation its own builder.

Once the builder has enough storage, repeated builds of the same shape can avoid
allocations. Creating maps and union variants with scalar, enum, string or byte
payloads can still allocate. Clear and reuse your maps across builds.
`Reset` retains up to 65,536 elements of capacity per element type.

## Verification

`wire.DefaultVerifyLimits()` accepts compatible schemas, verifies a checksum when
present and limits frames to 64 MiB. A zero `wire.VerifyLimits` leaves checksum
verification disabled. Pass options such as `wire.WithMaxBytes`, `wire.WithMaxDepth`
and `wire.WithMaxDAGExpandedPaths` to set application limits.

Strict verification requires the selected layout. Use `wire.WithStrictCanonical()`
for a full header and directory. Use `wire.WithStrictCompactRoot()` for a
[compact root](pwk1.md#compact-roots) and `wire.WithStrictShortHeader()` for a
[short header](pwk1.md#short-headers). You can combine the last two options. A layout
mismatch returns `wire.ErrNonCanonical`.
Strict mode rejects undeclared sections. Compatible mode skips them if the section
kind is non-zero and the ID is neither 0 nor 1, which are reserved for slabs.
The same rule applies to full verification and section and directory openers.

Strict mode also requires references to every string, blob, vector entry and owned
or tree record in encoder order. Compatible mode allows gaps for data that only
another revision references, such as a field added after the reader's schema.
Claims of ownership must still move forward so that two owners cannot claim the
same entry. The verifier still checks bounds, limits and entry contents.

Both modes check ownership and canonical record order with linear work. See
[schema compatibility](schema-compatibility.md) for schema changes that affect
record order.

`MaxDepth` limits the depth of the tree nodes a reader can reach from the external
roots. In compatible mode, tree nodes that only fields of another revision claim
cannot be reached from them and do not count, however many there are.

The encoder returns `wire.ErrCycleOrDAGBomb` when a `@tree` reaches the same node,
slice element or map of nodes twice. Copy a subtree or map to use it twice. A
`@dag` may share nodes. A cycle in a DAG returns the same error.

In strict mode, the checksum flag must match the chosen policy. To require a
checksum, encode with `wire.WithChecksum(true)` and verify with
`wire.WithRequireChecksum(true)`. Only skip UTF-8 checks on trusted input in
compatible mode.

A value of an `@open` enum that the reader's schema does not declare passes
compatible verification and decodes as its number. Strict verification rejects it with
`wire.ErrInvalidValue`. Replace an unknown member with a declared one before
re-encoding to avoid the same error from the encoder.

Use `wire.WithEncodeLimits(limits)` with verify-on-encode enabled to reject
frames that exceed your readers' limits. You can also set limits once:

- on a reusable encoder with `encoder.SetLimits(&limits)` or
  `NewEventEncoderWithLimits(&limits)`;
- on a builder with `builder.SetLimits(&limits)` or
  `NewEventBuilderWithLimits(&limits)`;
- in a `wire.EncodeOptions` value from `EventEncodeOptions(limits)` or
  `wire.EncodeOptionsWithLimits(limits)`.

Limits held by an encoder apply from the start of each call, in the same way
as `wire.WithEncodeLimits`. A frame that breaks a limit returns an error and
no bytes. Set `verify_on_encode_default true` in the schema's `emit` block to
make encoders use `wire.DefaultVerifyLimits()` when the caller passes no
limits. See [Resource limits](resource-limits.md#frame-encoding).

`wire.WithRequireFingerprint()` keeps compatible layout checks but rejects any frame
whose schema fingerprint differs from the reader's with `wire.ErrSchemaMismatch`.
For a full header, strict mode checks the fingerprint and compatibility ID.
Compatible mode can accept an unknown fingerprint if the compatibility ID
matches. A short header carries only the compatibility ID, even in strict mode.
Requiring a fingerprint rejects short headers.

To cache results per exact schema, use a full header and the 16-byte
fingerprint. The reader's fingerprint is `ExpectedEventSchemaFingerprint`.
For a frame, read
`SchemaFingerprint` from the header returned by `OpenEventHeader`. Compatible
revisions share a compatibility identifier.

A fingerprint salt makes each check hash the schema with SHA-256. Compute
`identity := NewEventIdentity(salt)` once and pass it to `VerifyEventWithIdentity`,
`OpenEventWithIdentity` or `encoder.EncodeWithIdentity` so verification and encoding
only compare bytes. `identity.SchemaFingerprint` is the salted cache key.

`OpenEventHeader` checks the header and root identifier in constant time. To check
the configured checksum and directory too, use a [partial opener](#partial-views).

Partial openers require a matching compatibility identifier. Strict mode
also checks the fingerprint on full headers. `WithRequireFingerprint()`
requires a matching fingerprint and rejects short headers. `OpenEventSection` and
`OpenEventDirectory` return `wire.ErrSchemaMismatch` for a salted frame. Use
`OpenEventSectionWithIdentity` or `OpenEventDirectoryWithIdentity` with the identity
from `NewEventIdentity(salt)` to open it.

## JSON inspection

Generate JSON helpers with `--emit-json-inspect` or `WithEmitJSONInspect(true)`.
`InspectEventJSON` verifies the frame and emits a JSON envelope with a default
16 MiB limit. `AppendInspectEventJSON` counts only the appended bytes against the
limit. A view's `AppendJSON` counts the existing prefix too and applies the
`MaxDepth` used to open the view. Fixed roots use the default depth limit.
`AppendJSONLimits` accepts both limits explicitly.
The inspectors take one optional salt and return `wire.ErrInvalidValue` when given more.
A non-positive byte limit selects `wire.DefaultMaxJSONBytes`. A depth of zero
selects `wire.DefaultMaxDepth`.

Like verification, JSON inspection counts the nodes on the current path within
one `@tree`, `@dag` or dynamic `value` towards `MaxDepth`. Each dynamic value
starts its count at 1. Records outside a tree or DAG, structs and unions add
no depth. JSON writers also cap depth at `wire.MaxJSONDepth` (16,384). Exceeding
that cap returns `wire.ErrJSONDepthExceeded`, which wraps `wire.ErrLimitExceeded`.

To inspect a frame as JSON without generated code, call
`periwinkle.InspectJSON` or `periwinkle.AppendInspectJSON` with a parsed
`*periwinkle.Schema`. They use `schema.JSONSchema()`. They check the frame
structure first, then check booleans, references, enum values, union tags,
padding and value ranges while they write the JSON. They do not check sort
order, DAG sharing or canonical floats. Use a generated verifier for those.

See [Resource limits](resource-limits.md) for the default size and depth limits.

## Compiler helpers

These functions in package `periwinkle` help editors and build tools:

- `schema.Declarations()` returns the source positions of declarations and
  their members.
- `GenerateWithDiagnostics` and `GenerateLineageWithDiagnostics` return the
  generated files together with vet warnings. Their `...Context` forms also
  take a context.
- `ModuleVersion()` returns the module version that generated headers use.
- `WithImportLoader` sets the `SchemaLoader` that reads `import` files.
  `NewRootLoader` reads files inside an `*os.Root`. `NewMapLoader` reads
  files from memory and returns an error for a key that is not a clean
  relative path.
- Import paths start at the loader's root, not at the importing file. A
  loader that also has a `LoadSchemaWithLimit` method gets the number of
  bytes it may read. It should return an error that wraps `ErrSchemaLimit`
  when a file is larger. Both built-in loaders have this method.
