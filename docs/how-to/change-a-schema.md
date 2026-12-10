# Change a published schema

Keep a copy of the deployed schema before editing. To add a field, append
it with a new `@since(N)` epoch and keep the existing field types and
order. For an optional record reference, an older frame can then supply
absence. For a scalar field, check that the type's zero value or the
declared default is meaningful.

Run the check with the deployed schema first.

```sh
periwinkle vet new.pwk
periwinkle compatibility old.pwk new.pwk
```

An accepted change exits with status 0. Generate the new package and test
it with a frame saved by your deployed writer. Check the value your new
field returns when its bytes are missing. See the
[worked tutorial](../tutorials/02-add-a-field.md) for this check.

Use `@deprecated` to retire a field when older readers accept zero bytes
there. The [compatibility rules](../reference/schema-compatibility.md)
cover fields that cannot be retired and graph changes that can break
compatibility. If a required change is rejected, keep both layouts in a
[lineage](read-a-lineage.md) and supply an upcaster.
