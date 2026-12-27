# Verification evidence

The [claim catalogue](../../hack/rocqhopper/claims.yaml) records the contract, evidence and assumptions for each ID below. See [How to read the verification evidence](../explanation/verification.md) for the scope of the checks.

## What Periwinkle guarantees

- Verifying a frame from an untrusted source returns an error for malformed input
  instead of panicking. The work is bounded by the limits you pass, including depth and
  node limits for `@tree` and `@dag` records, and graph checks use constant stack
  space (P-WIRE-PHASE0, P-WIRE-DIR, P-WIRE-LENGTHS, P-SLAB-STRING, P-CODEGEN-GRAPH).
- Limits are enforced where they are documented. Tightening a limit never admits a frame
  that was rejected before. Parsing, resolution, compatibility checks, generation and
  decompression also stop at their budgets (P-WIRE-LENGTHS, P-PARSER-LIMITS,
  P-SCHEMA-LIMITS, P-COMPAT-BOUNDED, P-CODEGEN-BUDGET, P-ZSTD-FRAMING). See
  [resource limits](resource-limits.md).
- The default build and the `-tags safe` build accept the same frames, report the same
  first error and return the same values. Indexed accessors check their index the same
  way in both builds (P-SAFE-UNSAFE, P-SAFE-INDEX).
- Encoding is canonical. For a fixed schema and options without a checksum
  or salt, values with the same field contents, raw float bits and `@dag`
  and `@shared` sharing produce identical bytes across architectures.
  Strict verification checks canonical layout. A strictly verified frame
  whose checksum has been checked when present can be decoded and
  re-encoded to the same bytes with the same options
  (P-CODEGEN-CANONICAL-ENCODE, P-CODEGEN-DECODE, P-WIRE-FLOAT).
- The same logical value and domain hash alike through the generated Go
  value, frame, view and decoded value entry points. A rename that keeps
  the field ID keeps its digest. The published vectors record the expected
  PWKD1 output (P-DIGEST-PATHS, P-DIGEST-EVOLVE, P-DIGEST-VECTORS).
  See [logical value digests](pwkd1.md).
- `CheckCompatibility` rejects breaking schema changes. Compatible readers read every
  change it accepts in both directions (P-COMPAT-EVOLVE).
- `WriteFiles` publishes each file with a rename, so readers see complete files. A later
  error can leave earlier files of the batch published (P-FS-ATOMIC).
- Dynamic values respect node and depth limits. Traversal keeps a pending sibling
  range per level, so the stack need only grow with nesting. See
  [verifying dynamic values](frame-apis.md#verifying-dynamic-values) for map
  entry limits and compatible reads (P-WIRE-CHECK, P-VALUE-CONVERT, P-VALUE-CODEC).
- A trusted slab split checks storage bounds and offset table size. The caller
  must first verify the slab contents (P-WIRE-SLAB).
- Runtime JSON inspection checks row widths, section ranges and output limits.
  Repeated vector slots select their first declaration in schema order
  (P-INSPECT-JSON).
- Schema loaders validate relative paths and bound reads. Import resolution
  preserves declaration order and reports failures before publishing a schema
  (P-IMPORT-LOADER, P-SCHEMA-IMPORTS).

## Proved and tested

Each claim lists the kinds of evidence behind it. The strongest kind is the claim's grade.

| Grade | Evidence | Claims |
| --- | --- | --- |
| S | A proof that the exported Rocq model refines the Go source, replayed in the Rocq kernel | 1 |
| K | A theorem checked by the Rocq kernel and certified by `rocqchk` | 37 |
| X | Exhaustive checking over a stated finite domain | 3 |
| C | A compiler fact, such as inlining, allocation or bounds check elimination | 14 |
| N | RocqHopper's search for counterexamples, differential and memory-effect checks | 16 |
| T | Go unit, fuzz, race and golden tests | 13 |

"Proved" in this documentation means grade S or K, which covers 38 of the 84 claims.
Grade X is complete for its domain but proves nothing beyond it. Grade C is a fact the
compiler reports for the current build. A successful N or T check covers only the
cases exercised. The catalogue also uses grade I for static inference and grade D
for a documented contract. Neither is the strongest grade of any claim.

A grade identifies the strongest evidence for one part of a claim. A compiler
check on an import helper, for example, does not establish that all import graphs
resolve correctly. The [catalogue](../../hack/rocqhopper/claims.yaml) lists tests,
probes and premises separately. Run `make test-guards` to check the catalogue
links and grade counts. `make test-rocqhopper` also checks that the compiler can
inline every function marked with `//rocq:inline`.

A successful run can leave some proof obligations undecided, and only certified results
carry a checked certificate. The check reports list which checks ran and which
obligations remain open.
