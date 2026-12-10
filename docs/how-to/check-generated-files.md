# Check generated files in CI

Run generation in check mode after changing a schema or the options used to
generate it. Use the same compiler, inputs and flags as the write step.

From the [event project](../tutorials/01-read-an-event.md), run the following
command after generating the package.

```sh
periwinkle generate --out event --emit-tests --check --diff event.pwk
```

A current package exits with status 0. Missing or stale files give status 1.
`--diff` shows the changes if the existing output fits the read limits.
Oversized files are listed as stale. Check mode leaves the working tree intact.
Regenerate without `--check` or `--diff`, review the changes and rerun the
check.

See [CLI output and exit status](../reference/cli.md#exit-status) and
[generation settings](../reference/generation.md) when adding the command to CI.
