# Generation settings

These defaults apply when neither the schema nor the caller selects an
option. Go option names belong to package `periwinkle`. Configure output
files and budgets through the [CLI](cli.md#generate) or the
[Go compiler API](../../doc.go).

| CLI flag | Go option | Schema key | Default and effect |
| --- | --- | --- | --- |
| `--emit-encoder` | `WithEmitEncoder` | `encoder` | On. Supplies `Encode<Root>` and the reusable encoder. The builder also requires encoding. |
| `--emit-builder` | `WithEmitBuilder` | `builder` | On with the encoder. Supplies the reusable arena builder. |
| `--emit-views` | `WithEmitViews` | `views` | On. Supplies full views and enables their openers, decoding and partial or trusted views according to their own settings. |
| `--emit-decode-mode` | `WithDecodeMode` | `decode` | `full`. Use `root` to keep only root decoding or `none` to omit owned decoding. |
| `--emit-decode` | `WithEmitDecode` | `decode` | Boolean form of the decode setting. `false` selects `none`. |
| `--emit-partial-views` | `WithEmitPartialViews` | `partial` | On with views. Supplies partial record, section and directory views. |
| `--emit-trusted-view` | `WithEmitTrustedView` | `trusted` | Follows the partial view setting by default. Set it explicitly to enable or disable all [trusted openers](frame-apis.md#reading-a-verified-root) independently of partial views. |
| `--emit-salted-identity` | `WithEmitSaltedIdentity` | `identity` | On. Supplies identity types, `WithIdentity` entry points and canonical schema literals for salts. |
| `--emit-verify-on-encode` | `WithEmitVerifyOnEncode` | `verify_on_encode` | On. Lets the encoder verify the result when given `EncodeOptions.Limits` or `encoder.SetLimits`. |
| | | `verify_on_encode_default` | Off. Enable it in `emit` to verify with the [root's default limits](resource-limits.md#frame-verification) when no limits are supplied. Requires `verify_on_encode`. |
| `--accessors` | `WithAccessors` | `accessors` | `all`. Selects optional getter families. |
| `--emit-tests` | `WithEmitTests` | | Off. Supplies generated Go tests. |
| `--emit-json-inspect` | `WithEmitJSONInspect` | | Off. Supplies JSON inspection helpers. |
| `--emit-digest` | `WithEmitDigest` | | Off. Supplies [PWKD1](pwkd1.md) digest helpers. |

`WithEmitRocqDirectives` is a Go option for proof instrumentation. It is
off by default.

## Generated file headers

Each generated file starts with a header that names the Periwinkle version
that wrote it. By default this is `periwinkle.ModuleVersion()`. Use
`WithGeneratorVersion` to set another version, for example so the output
does not change between builds. The version may start with `v`, then must
start with a digit. It can only use the characters `0-9`, `A-Z`, `a-z`, `.`,
`+` and `-`, and must be at most 128 bytes long. Other values make
generation fail with `periwinkle.ErrInvalidGeneratorVersion`. The header
drops a leading `v` and any build metadata after `+`, such as `+dirty`, so
the header does not depend on the state of the working tree.

`periwinkle.ModuleVersion()` uses the release version embedded in the CLI,
then the Periwinkle module version from Go build information. If neither is
available, as with a local module replacement, the header uses
`0.0.0-devel` (`periwinkle.Version`).

## Schema emit block

Place an optional `emit` block after the `schema` line and before type
declarations. It controls the Go package you generate. It leaves the
canonical schema and fingerprint intact.

```pwk
emit {
    encoder   true
    builder   false
    decode    none
    partial   false
    trusted   true
    accessors pinned, bytes
}
```

Explicit CLI flags or Go options override the schema for the corresponding
setting. Bare defaults leave a schema choice in effect. In Go,
`WithDecodeMode(DecodeModeDefault)` restores the schema setting after
earlier decode options. A later `WithEmitDecode(true)` keeps an earlier
`DecodeModeRoot` or selects `DecodeModeFull`. The CLI refuses conflicting
boolean and explicit decode modes.

## Dependencies

- Generated tests and lineages require the encoder, views, a decoder and
  salted identity. Generated tests also require the builder. Root-only
  decoding can satisfy the decoder requirement. JSON inspection requires
  views and salted identity. Incompatible feature combinations give
  `periwinkle.ErrIncompatibleGenerateOptions`.
- `--emit-views=false` removes view entry points and decoders. Verifiers
  stay available with verify-on-encode enabled. Combining it with
  `--emit-verify-on-encode=false` can omit the verifiers. Header-only
  openers are still available for the generated root.
- When salted identity is disabled, generation omits reusable identity
  objects and schema hashing for salts. Check the [frame API contract](frame-apis.md#verification)
  before deploying a reader or writer for salted frames.

## Optional accessors

Pass `all`, `none` or a comma-separated list of families to `--accessors`.
Spaces around names are ignored. An empty item, including a trailing comma,
is a usage error. In Go, combine the corresponding constants with `|`.

- `pinned` (`periwinkle.AccessorPinned`) adds `TitlePinned` and `TagsPinnedAt`.
  These borrow strings unless you build with `-tags safe`.
- `bytes` (`AccessorBytes`) adds `TitleBytes` and `TagsBytesAt` for borrowed bytes,
  `Find<Map>Bytes` lookups and the `ByBytes` lookups.
- `reference` (`AccessorReference`) adds slab references such as `TitleReference`
  and `TagsReferenceAt`.
- `iter` (`AccessorIter`) adds `iter.Seq` and `iter.Seq2` methods on slices and maps.
- `counts` (`AccessorCounts`) adds root view methods for sizing storage before
  reading records. A missing section counts as zero.

`<Record>Count` counts records of one type across the frame. A root outside a
cycle appears only once and has no count method. DAG records keep their count
method even when you omit `counts`.

For a slice with its own vector section, `<Record><Field>ElementCount` counts
elements across all records. For example, `ItemTagsElementCount()` counts all
tags in the frame for `Item.Tags []string`. Slices of records without `@dag` or
`@shared` use the record table directly. Use `<Record>Count` for those slices.

The schema reserves count method names even when you omit `counts`. If a root
field such as `ItemCount` conflicts with the count method for `Item`, rename
the field to resolve `P013`.

When views are enabled, plain accessors such as `Title()` and `TagsAt(i)` remain
available. Decoding keeps `reference` accessors. JSON inspection keeps `bytes` and
`reference`. Generated tests keep every family. If you enable digests and
views, include `bytes` unless JSON inspection or generated tests already
supply it.
