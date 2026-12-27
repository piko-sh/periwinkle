# Resource limits

These limits apply at the CLI, schema compiler and frame entry points. See the [CLI reference](cli.md) for argument and exit status rules.

## Files and batches

Use `--root` to confine CLI input and output to a directory. The CLI resolves
a relative root once. Give file and import paths relative to that directory,
even when the entry schema is in a subdirectory. Generation replaces each
file atomically. If a later write fails, earlier files may already have changed.

The CLI refuses symbolic links and files with more than one hard link below the root.
The `--root` path itself may contain symbolic links. Without `--root`, the working
directory is the root for every path inside it, whether you write the path as relative
or absolute. For a path outside the working directory, the directory that contains the
named file or directory is the root. The root must already exist. Only `generate`
creates directories, and only for `--out`. The CLI confines reads and `fmt -w` to
the file's directory and confines generated writes to the output directory.

The command exits with status 1 for missing, refused or oversized input, for a refused
or invalid `--out` and for schema diagnostics. `generate --check` and `--diff` report
an existing file larger than the read limits as stale.

| Option | Default limit |
| --- | --- |
| `--max-bytes` | 16 MiB per schema or 64 MiB per frame for `inspect` |
| `--max-schema-bytes` | 16 MiB for the `inspect --schema` file |
| `--salt` | 1,024 decoded bytes for `inspect` (`periwinkle.MaxInspectSaltBytes`) |
| `--max-total-bytes` | The larger of 16 MiB and `--max-bytes` per batch or lineage |
| `--max-revisions` | 64 revisions per lineage |
| `--max-dir-entries` | 1,024 directory entries per lineage |
| `--max-generated-file-bytes` | 64 MiB per generated file |
| `--max-generated-total-bytes` | 256 MiB of generated output |

In Go, pass `WithMaxGeneratedFileBytes` and `WithMaxGeneratedTotalBytes` to
`GenerateContext` or `GenerateLineageContext`. Pass `WithMaxRevisions` to `NewLineage`
to change the limit of 64 revisions (`DefaultMaxLineageRevisions`). A non-positive
value restores the default.

`WriteFiles` and `WriteFilesContext` create new files with mode 0600 and keep the
permission bits of files they replace. They reject a batch with two names that differ
only in letter case.

Generation stops with `ErrGeneratedOutputLimit` when a file would exceed its limit.
Peak memory grows with the file limit, so a service that generates code from
untrusted schemas should lower `WithMaxGeneratedFileBytes` to match its memory budget.

The file prefix defaults to the schema name. Use `--prefix` or `WithFilePrefix` to
override it. The last component must start with an ASCII letter, a digit or a
non-ASCII character. Go ignores files that begin with `_` or `.`.

## Schema parsing

`Parse`, `ParseNamed` and `Format` accept the same options as their context-aware
counterparts. Non-positive limits restore the defaults, which the package exports as
`DefaultMax...` constants.

| Option | Default |
| --- | --- |
| `WithMaxSchemaBytes` | 16 MiB |
| `WithMaxTokens` | 1,000,000 tokens including comments, across the root schema and all imported files |
| `WithMaxTypeDepth` | 32 levels, with a hard limit of 256 (`MaximumTypeDepth`) |
| `WithMaxDeclarations` | 16,384 declarations |
| `WithMaxRoots` | 1,024 `@root` records |
| `WithMaxFields` | 65,536 fields, enum members and union variants in total |
| `WithMaxIdentifierBytes` | 4,096 bytes |
| `WithMaxDiagnostics` | 64 findings including any omission notice |
| `WithMaxFormattedBytes` | 64 MiB |
| `WithMaxImportDepth` | 16 nested imports, with a hard limit of 64 (`MaximumImportDepth`) |
| `WithMaxImportedFiles` | 64 distinct imported files, with a hard limit of 1,024 (`MaximumImportedFiles`) |
| `WithMaxTotalSchemaBytes` | 16 MiB across the root schema and all imported files |

`WithMaxTypeDepth` counts both the nesting inside one type expression and structs
stored inside structs. Parsing, layout, vetting, compatibility checks and fingerprints
all use the same limit. Only the file size and token count bound a single string
literal or comment.

`WithMaxSchemaBytes` applies to each imported file as well as the entry
schema. A loader that has a `LoadSchemaWithLimit` method gets the smaller of
that limit and the bytes left in `WithMaxTotalSchemaBytes`. A file that is
too large fails with an error that wraps `ErrSchemaLimit`.

Raise these layout and validation budgets when a large schema needs more work.

| Option | Default |
| --- | --- |
| `WithMaxTypeExpansion` | 1,048,576 inline fields, union cases and type nodes in total, with a hard limit of 1,073,741,824 |
| `WithMaxGraphWalkSteps` | 65,536 path steps in each recursive group and 16 times that across the schema, each with a hard limit of 1,073,741,824 |
| `WithMaxGraphPathDepth` | 12 records and unions between two graph vertices, with a hard limit of 256 |

Larger values for these options use the hard limit.

A schema that breaks a parse limit or a work budget fails with `ErrSchemaLimit` or
the diagnostic code `P000`. When a broken file only fills the diagnostic list, the
error is still `ErrSchemaSyntax`, and the last diagnostic says how many were omitted.
If formatting alone exceeds `WithMaxFormattedBytes`, `Format` returns no output
and wraps `ErrSchemaLimit` without a `*ParseError`.

The wire format allows up to 65,533 schema sections, epoch numbers up to 4,096,
64 presence bits per epoch and 256 vertex kinds per recursive group. Fixed arrays can nest up to
16 levels and hold at most 65,535 elements in each dimension. Frames must fit within
`wire.MaxWireBytesV1`, which is 8 bytes less than 2 GiB.

## Frame verification

Pass `nil` to a generated opener or verifier to use the root's default limits.
The initial policy, `wire.DefaultVerifyLimits()`, verifies any checksum present.
Passing `&wire.VerifyLimits{}` leaves checksum verification disabled.

`Set<Root>DefaultLimits(limits)` sets a program-wide default for that root
across all revisions. Openers, verifiers, generated JSON inspectors and frame
digests use the default when you pass `nil`. Trusted full openers apply the
[trusted frame checks](frame-apis.md#reading-a-verified-root). Encoders use
the default only with `verify_on_encode_default true`.

The setter stores a normalised copy without `Scratch` because concurrent
checks need separate scratch space. You can replace the default during use.
Calls that already selected limits keep them. Pass `nil` to the setter to
restore the standard defaults. In a library, pass limits directly to each
call to avoid changing other callers' defaults.

See [Set verification limits](../how-to/verify-a-frame.md#set-verification-limits) for a working example.

By default, frames can contain up to 64 MiB and reach a depth of 256. For directed
acyclic graphs, `WithMaxDAGNodes` limits distinct nodes and `WithMaxDAGExpandedPaths`
limits the paths that start at any one node when shared paths are expanded. The
defaults are 65,536 nodes and 1,000,000 paths per node. The path limit applies to
each node on its own, not to the frame: a frame with many roots that each reach a
node near the limit stays valid. Readers that expand shared nodes into a tree should
memoise them or set their own budget on the total. Verification walks trees and
graphs without recursion, so a deep frame needs a higher `WithMaxDepth` but no extra
goroutine stack.

`WithMaxBytes` cannot raise the v1 frame size ceiling. These options limit the
shape of the whole frame.

| Option | Default |
| --- | --- |
| `WithMaxSections` | 256 sections |
| `WithMaxRecordsTotal` | 4,000,000 records, vector elements and dynamic `value` nodes and map entries |
| `WithMaxStrings` | 1,000,000 strings |
| `WithMaxBlobs` | 1,000,000 blobs |
| `WithMaxRecordStride` | 65,536 bytes per record |
| `WithMaxDepth` | 256 nodes on the longest tree, DAG or dynamic `value` path |
| `WithMaxDAGNodes` | 65,536 nodes in each DAG |
| `WithMaxDAGExpandedPaths` | 1,000,000 expanded paths from each DAG node |

Three options limit the size of individual values. They have no limit by default.

| Option | Limits |
| --- | --- |
| `WithMaxStringBytes` | Bytes in each string |
| `WithMaxBlobBytes` | Bytes in each `[]byte` value |
| `WithMaxSliceLength` | Elements in each slice and entries in each map |

A frame that breaks one of these limits fails with `wire.ErrLimitExceeded`. Zero
restores the default.

## Frame encoding

The encoder can write frames that exceed a reader's limits, such as a tree deeper
than 256 levels under the default limits. Pass your readers' limits to the encoder
to reject these frames when writing.

With verification enabled, the encoder checks each frame against the supplied
limits and returns the first failure. The same limits apply when measuring
dynamic `value` fields, so `wire.WithMaxDepth` also controls their nesting.

Without explicit limits, the encoder skips verification unless the schema
sets `verify_on_encode_default true`. In that case it uses the root's default
limits. Encoders generated without verification support reject non-nil limits
with `wire.ErrUnsupportedFlags`.

See [Working with frames](frame-apis.md) for checksum and compatibility settings.

## Dynamic value conversion

`wire.ValueFromAny`, `Value.ToAny` and `ValueView.ToAny` accept per-call
[conversion options](frame-apis.md#converting-to-and-from-go-values).
Non-positive limits have no effect. Larger limits are capped at the maximum.

| Option | Default | Maximum |
| --- | --- | --- |
| `WithValueMaxDepth` | 128 levels of nested lists and maps | 4,096 |
| `WithValueMaxNodes` | 1,048,576 values | 4,294,967,295 |

On 32-bit systems, the `int` argument limits `WithValueMaxNodes` to
2,147,483,647. The node count includes the root, every list element and
every map value. Map keys do not count. A byte slice counts as one value.

A conversion that breaks a limit fails with `wire.ErrValueTooDeep` or
`wire.ErrValueTooManyNodes`. Both wrap `wire.ErrLimitExceeded`. The limits of the
frame still apply when you encode or verify the result.
