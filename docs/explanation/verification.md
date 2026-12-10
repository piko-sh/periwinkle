# How to read the verification evidence

When you open a frame, the generated verifier checks the bytes against
the schema and the policy you supplied. The repository records evidence
for those checks in a [claim catalogue](../../hack/rocqhopper/claims.yaml).
Each claim names a contract, the source it covers and the assumptions
it relies on. The [evidence reference](../reference/verification-evidence.md)
lists the grades and the runtime properties they address.

A Rocq theorem establishes a property of the checked model, within its
premises. A finite check covers the specific domain it enumerates. A
compiler fact applies to the inspected build. Counterexample searches
and Go tests exercise the cases they run. A successful run can leave
obligations open. Use the report to see which checks ran and which
results carry certificates.

## What the proofs assume

The catalogue records the assumptions per claim. For example, the
wire claims depend on the Rocq 9.3.0 kernel where applicable, on
RocqHopper's translation between Go and Rocq, and on relevant Go
compiler and runtime behaviour. The Go toolchain in the evidence
catalogue is 1.27.0. A model of file publication also depends on
`os.Root` confinement and the filesystem operations `O_EXCL`,
`fsync` and atomic `rename`.

The proof or test covers the expression stated in the claim. For a
canonical encoding claim, check the layout, schema identity and
sharing assumptions before applying it to frames from a different
writer or policy. For allocation evidence, check which path and
build were measured.
