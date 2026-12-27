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
| `Open<Root>TrustedFull` | Checks schema identity, bounds and references for [trusted frames](#reading-a-verified-root). Skips checksum, UTF-8 and strict canonical checks. | A full borrowed view. |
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

Use `OpenEventTrustedFull(buffer, limits)` for nested views, strings, blobs
and dynamic values in a trusted frame. The frame length in the header must
match the buffer length. The opener checks the directory, slab offsets and
record references before returning a borrowed view. Out-of-bounds references
fail at open time so accessors can follow them safely.

`OpenEventTrustedFull` skips the CRC32C, UTF-8 and strict canonical checks.
Do not pass bytes from the network or from disk to it unless `OpenEvent` has
already accepted them.

Pass `nil` for the root's default limits. The opener checks the frame size
against `MaxBytes` and applies numeric limits to slab, record and dynamic
value checks. The unsalted compatibility ID must match. For full headers,
strict mode or `wire.WithRequireFingerprint()` also requires a matching
fingerprint. For short headers, the trusted opener checks only the
compatibility ID. An identity mismatch returns `wire.ErrSchemaMismatch`.

`OpenEventTrustedFullSkipIdentity(buffer, limits)` omits the identity checks.
Use it only when you already know the frame's schema, for example after
verifying a salted frame with `OpenEventWithIdentity`.

## Dynamic values

A field, slice, map value or union variant of the built-in `value` type is a
`wire.Value` in Go structs and a `wire.ValueView` on views. A `ValueView`
reads the frame bytes without copying. Use these methods to read it:

- `Kind` reports the type of the value.
- `AsBool`, `AsInt`, `AsUint`, `AsFloat`, `AsString`, `AsStringBytes`,
  `AsBytes` and `AsTime` read a single value.
- `AsTimeParts` reads Unix nanoseconds and the zone offset in seconds
  without allocating.
- `ListLen`, `ListAt` and the `List` iterator read a list.
- `MapLen`, `MapKeyAt`, `MapKeyBytesAt`, `MapValueAt`, `FindMapKey`,
  `FindMapKeyBytes` and the `Map` iterator read a map. Keys come in sorted
  order.
- `Decode` copies the value into a `wire.Value`. It stops at
  `ValueTable.MaxDepth`. `DecodeWithLimits` also takes a `MaxDepth` and a
  byte limit for the copied strings, keys and bytes, and returns an error
  when the value is larger.

### Times

`wire.TimeValue(t)` stores the instant and its zone offset. The instant must
fit in signed 64-bit Unix nanoseconds, from `1677-09-21T00:12:43.145224192Z`
through `2262-04-11T23:47:16.854775807Z`. The offset must be less than 24 hours
east or west of UTC. Periwinkle v0.3.0 readers reject frames containing times.

`AsTime` returns a time in a fixed zone with the stored offset, or UTC for a
zero offset. If the instant or offset is out of range, `AsTime` reports false
and encoding fails with `wire.ErrInvalidValue`. Use `wire.ValueFromAny(t)` to
detect the error before encoding.

JSON inspection writes RFC 3339 timestamps with nanosecond precision. RFC 3339
uses whole minutes for zone offsets. Inspection truncates the offset towards
zero and adjusts the local time to preserve the instant.

### Converting to and from Go values

`wire.ValueFromAny` converts a Go value to a `wire.Value`. Call `ToAny` on
a `wire.Value` or `wire.ValueView` to read it back. The result uses the Go
types below, even when the input used a named type.

| Input to `ValueFromAny` | Default `ToAny` result |
| --- | --- |
| `nil`, a nil pointer, interface, slice or string-keyed map | `nil` |
| Booleans and strings | `bool` or `string` |
| Signed integers | `int64` |
| Unsigned integers | `int64` when they fit, otherwise `uint64` |
| `float32` or `float64` | `float64` |
| `time.Time` | `time.Time` with the original zone offset |
| `time.Duration` | `int64` nanoseconds |
| `wire.Value` or `*wire.Value` | Same dynamic value, validated against depth and node limits |
| Other `encoding.TextMarshaler` values | `string` from `MarshalText` |
| Byte slices and arrays | `[]byte` |
| Other slices and arrays | `[]any` |
| Maps with string or named string keys | `map[string]any` |

`ValueFromAny` follows pointers and interfaces. It shares plain `[]byte`
inputs, so keep their contents unchanged while using the result. It copies
named byte slices and byte arrays.

By default, `ToAny` copies byte slices. On a view it also copies strings and
map keys. With `wire.WithValueZeroCopy(true)`, keep the source alive and
unchanged while any borrowed data is in use. Builds with the `safe` tag
still copy strings and map keys.

Both `wire.Value.AsTimeParts` and `wire.ValueView.AsTimeParts` return
the Unix timestamp in nanoseconds, the offset east of UTC in seconds
and a success flag. Use them to read or re-encode an instant without
allocating a time zone. A different value kind or an invalid offset
returns `0, 0, false`.

Pass options to `ValueFromAny` to change the defaults.

| Option | Effect |
| --- | --- |
| `wire.WithValueNilAsNull(false)` | Nil slices and maps become empty containers. |
| `wire.WithValueUintAsInt(false)` | Unsigned integers stay unsigned. |
| `wire.WithValueDurationAsInt(false)` | Durations use text such as `"1.5s"`. |
| `wire.WithValueTextMarshaler(false)` | Uses the Go kind without calling `MarshalText`. |
| `wire.WithValueStructHandler(f)` | `f` supplies a supported replacement for a struct. |

A struct that needs a handler fails with `wire.ErrValueStruct` if no handler
is set or the replacement itself needs a handler. Unsupported types, invalid
times and failures in a handler or `MarshalText` match `wire.ErrValueUnsupported`.
Nested errors identify the list index or map key.

Set [depth and node limits](resource-limits.md#dynamic-value-conversion)
for either direction.

### Verifying dynamic values

Verification checks node padding, canonical floats, time offsets, sorted
map keys, string references and blob order. It rejects cycles and shared
nodes and enforces `MaxDepth`, `MaxSliceLength` and `MaxRecordsTotal`.

Each dynamic value counts its depth from 1, whatever the depth of the record
that holds it. Strict verification also rejects map entries that are shared
or that no map uses. The dynamic value verifier has inline storage for
2,048 nodes, 2,048 map entries and depth 256. A fresh verifier needs
no heap allocation for its traversal within all three limits. Count map
entries separately because a null value needs no extra node.

`ValueVerifier.VerifyRef` checks blob order from the supplied cursor.
In compatible mode, `Finish` checks the structure and depth of remaining
roots from newer schemas. It has no cursor for those omitted roots and
does not check their blob order.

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

Per-call limits override the encoder's limits. If neither is set,
`verify_on_encode_default true` in the schema's `emit` block enables
verification with the [root's default limits](resource-limits.md#frame-verification).
A failed check returns an error and no frame.

`wire.WithEncodeLimits` and `wire.EncodeOptionsWithLimits` enable the required
frame features. A full header gets a checksum when `RequireChecksum` is set.
Strict mode also enables the requested compact root or short header layout.
A short header cannot carry a required checksum, so that combination fails.

Use `EncodeOptions.With` to apply more options in order. The encoder reapplies
the requirements before writing, so `wire.WithChecksum(false)` cannot disable
a required checksum.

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

For salted frames, pass `periwinkle.WithInspectSalt(salt)` after the byte
limit. Use the same bytes you passed to `wire.WithFingerprintSalt`.
The option copies the salt. An empty salt selects the unsalted identity.
Inspection rejects salts longer than `periwinkle.MaxInspectSaltBytes`
with `periwinkle.ErrInspectSaltTooLong`.

`schema.Identity(salt)` returns the expected compatibility ID and fingerprint.
Inspection always checks the compatibility ID. Strict mode also checks the
fingerprint on full headers. `wire.WithRequireFingerprint()` requires a
matching fingerprint and rejects short headers. A missing or incorrect salt
for a salted frame causes `wire.ErrSchemaMismatch`.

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
