# Periwinkle CLI

Run `periwinkle <command> [flags] [arguments]`. Put options before the
paths. Run `periwinkle help` for command names or
`periwinkle <command> --help` for options and defaults.

The [resource limits](resource-limits.md#files-and-batches) reference
covers file confinement, the shared `--root` flag and all byte and
directory limits. The Go command's [package documentation](../../cmd/periwinkle/doc.go)
describes the same exit status contract.

Paths in schema `import` declarations start at the import root, not at the
importing file. The import root is `--root` when set. Otherwise it is the
directory of the schema file named on the command line, or the lineage
directory. Imported files must stay inside that root. `vet`,
`compatibility`, `generate` and `inspect --schema` all load imports this way.

## fmt

```text
periwinkle fmt [-w | --check] [<schema.pwk> ...]
```

With filenames, the command reads each schema in order. With no paths,
it reads standard input. By default it writes formatted bytes to standard
output. Use `-w` to replace named files, or `--check` to list unformatted
inputs on standard output and exit with status 1. The list uses `<stdin>`
for standard input. Formatting continues after invalid schema input and
stops on operational errors. Accepts `--root`, `--max-bytes` and
`--max-total-bytes`.

## vet

```text
periwinkle vet <schema.pwk> [<schema.pwk> ...]
periwinkle vet [--lineage] <lineage-directory>
```

Parse and check schemas or one lineage. The CLI infers lineage mode for a
single directory and rejects mixed file and directory arguments. It
prints diagnostics to standard error. See the [diagnostic catalogue](diagnostics.md).
Accepts the [lineage and input flags](#lineage-and-input-flags).

## compatibility

```text
periwinkle compatibility <old.pwk> <new.pwk>
periwinkle compatibility [--lineage] <lineage-directory>
periwinkle compatibility [--lineage] <old-directory> <new-directory>
```

Compare two schemas, validate one lineage, or compare two lineages. Put the
deployed input first in comparisons. Without `--lineage`, the command
recognises directory arguments and rejects a mix of files and directories.
It reports findings on standard error. Accepts the
[lineage and input flags](#lineage-and-input-flags).

## generate

```text
periwinkle generate [flags] <schema.pwk> [<schema.pwk> ...]
periwinkle generate [--lineage] [flags] <lineage-directory>
```

Generate Go source into `--out` (default `.`). Set `--prefix` to
override the filename prefix. The default prefix is the schema name.
The command recognises a single lineage directory, with or without
`--lineage`. Vet warnings go to standard error, even when generation
succeeds. `--check` reports missing and stale files. `--diff` also uses
check mode and prints unified diffs where existing output fits the read
limits. Oversized files get a diagnostic. Both modes exit with status 1
when they find differences and leave output files untouched. The write
mode publishes each file separately and preserves existing permissions.

The [generation settings](generation.md) list all surface flags. This
command also accepts the [lineage and input flags](#lineage-and-input-flags),
`--max-generated-file-bytes` and `--max-generated-total-bytes`.

## inspect

```text
periwinkle inspect [--schema <schema.pwk>] [--strict] [--json] [--salt <hex>]
                   [--max-json-bytes <bytes>] <frame.pwkbin>
```

Print the header and section directory to standard output. The command
checks the header, required checksum policy, directory, root section and
string and blob slabs. It checks a CRC32C when present. With `--schema`,
it also checks the recognised roots, section layout and schema identity.
It matches the fingerprint in strict mode with a full header and the
compatibility ID otherwise. `--strict` applies canonical structural
checks using the layout and checksum flags in the input header. A success
line starts with `structure: OK`. Findings go to standard error.

With `--schema`, use `--salt <hex>` to supply the writer's fingerprint salt
in hexadecimal. Both text and JSON inspection use the salt for identity
checks. An empty salt selects the unsalted identity. A mismatched salt
causes a schema mismatch and exit status 1.

The command exits with status 2 for invalid hexadecimal, a salt longer than
1,024 decoded bytes or a non-empty salt without `--schema`.

`--json` prints the frame contents as JSON instead of the text summary. It
needs `--schema` and does not run the Go toolchain. The command first runs
the structural checks above. If they fail, it prints the finding and exits
with status 1. It then checks each value against the schema while it
writes the JSON: booleans, references, enum values, union tags, padding and
value ranges. `--max-json-bytes` limits the output size.

The JSON mode does not check sort order, DAG sharing or canonical floats.
To check those, and to check record contents fully, use a
[generated verifier or full opener](frame-apis.md#entry-points).

The CLI accepts `--root`, `--max-bytes` (64 MiB by default),
`--max-schema-bytes` (16 MiB by default) and `--max-json-bytes` (16 MiB by
default). `--max-json-bytes` must be positive.

## version

`periwinkle version` prints compiler, wire format and Go versions to
standard output. It takes no positional arguments.

## Lineage and input flags

| Flag | Meaning |
| --- | --- |
| `--lineage` | Treat directory input as a schema lineage. |
| `--pkg` | Override the generated Go package name for a lineage. This lets revision schemas declare different package names. |
| `--max-revisions`, `--max-dir-entries` | Bound the revisions retained and directory entries scanned. |
| `--root` | Confine file access to the named directory. |
| `--max-bytes`, `--max-total-bytes` | Bound the bytes per input and across a batch or lineage. |

See [file and batch limits](resource-limits.md#files-and-batches) for defaults.
`fmt` also accepts the last two rows.

## Exit status

| Status | Meaning |
| ---: | --- |
| 0 | Success or a help request. |
| 1 | A failed check, schema error, missing input, or a rejected path or budget. |
| 2 | Invalid command arguments. |
| 3 | Cancellation or operational failure. |
