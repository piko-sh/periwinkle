# Schema diagnostic codes

Use `errors.As` to get a `*ParseError` after parsing fails or a `*VetError` when
generation fails a semantic check. Both carry a list of diagnostics.
For parse failures, use `errors.Is` to distinguish
`ErrSchemaSyntax`, `ErrSchemaEncoding` and `ErrSchemaLimit`. Line and column numbers
start at one. A zero indicates an unknown position. Columns count Unicode code
points, so a tab advances one column.

The functions that take a context return `ErrNilSchema` or `ErrNilLineage` for a nil
input, as `Generate` and `GenerateLineage` do. `Vet` and `CheckCompatibility` cannot
return an error, so they report a nil schema as `P002`, and `VetLineage` reports a nil
or empty lineage as `P060`. They report any other failure that stops the check as
`P000`.

| Code | Problem |
| --- | --- |
| `P000` | A parse limit, work budget or layout limit, the diagnostic limit itself, or a check that stopped before it finished |
| `P001` | No `@root` record |
| `P002` | A nil schema |
| `P003` | Two top-level declarations with the same name |
| `P004` | An unknown or unsupported type |
| `P005` | Two fields or variants with the same name |
| `P006` | Two enum members with the same name or value |
| `P007` | An enum value outside the range of its underlying type |
| `P008` | An empty enum, union or struct |
| `P009` | An `@id` outside 2 to 65534, or no section IDs left |
| `P010` | Two records with the same `@id` |
| `P011` | An invalid package name or identifier |
| `P012` | A name that uses or collides with the `_Map_` or `_Vector_` prefix, or produces a Go name that starts with `pwk` |
| `P013` | A Go keyword, the reserved name `value`, or a name that collides with generated code |
| `P014` | An attribute repeated on one declaration |
| `P015` | Text that does not follow the grammar |
| `P016` | Text that is not valid UTF-8 |
| `P017` | An integer with a leading zero or outside the 64-bit range, or a float outside the float64 range |
| `P020` | More than 64 presence bits in one epoch |
| `P021` | `@raw_ieee754` on a type that is not a float |
| `P022` | `@nullable` on a type other than `?string` |
| `P023` | A default value of the wrong type or out of range |
| `P024` | A default value on an optional field |
| `P025` | A missing, skipped or too large `@since` epoch |
| `P026` | A struct field that cannot be stored inline |
| `P027` | Structs that contain themselves |
| `P028` | An invalid fixed array `[N]T` |
| `P029` | A union tag of 0 or a repeated tag |
| `P030` | A union payload type that is not supported |
| `P031` | Two union variants that own the same record table |
| `P032` | An invalid `@sorted_by` field |
| `P033` | A map key other than `string`, an optional map or a nested map |
| `P034` | A nested slice `[][]T` or an optional slice `?[]T` |
| `P035` | A deprecated field used as a `@sorted_by` key |
| `P036` | An enum whose underlying type is not an integer |
| `P037` | `@shared` or `@sorted_by` on a root record |
| `P038` | A reference to a root in a schema with several roots |
| `P039` | A record level `@since` on a record that is not a secondary root, or beyond the maximum epoch |
| `P040` | A `@shared` record inside a `@tree` cycle |
| `P041` | A cycle without `@tree` or `@dag` |
| `P042` | A cycle with more than one `@tree` or `@dag` record |
| `P043` | A reference into a cycle that bypasses its `@tree` or `@dag` record |
| `P044` | Graph attributes that cannot be combined |
| `P045` | `@tree` or `@dag` on a record that is not in a cycle |
| `P046` | A `@tree` slice that points to a `@dag` or `@shared` record in its cycle |
| `P047` | A record with no finite value |
| `P050` | A struct whose padding shrinks if its fields are reordered (warning) |
| `P060` | A nil or empty lineage, a revision number of 0, or too many revisions |
| `P061` | Repeated, unsorted or non-consecutive revisions |
| `P062` | Revisions with different schema, package or root names, or a later revision that drops or renames a root |
| `P063` | Two revisions with the same wire identity |
| `P064` | A revision that could use `@since` instead (warning) |
| `P065` | Go names that collide across revision files |
| `P067` | A lineage that moves from one root to several, which renames the generated lineage API from `<Root>` to `<Schema>` prefixes (warning) |
| `P070` | A cyclic schema import |
| `P071` | An invalid or escaped import path, or a missing import loader |
| `P072` | A missing imported schema file, an unknown qualified type, or a bare type name that no visible schema declares |
| `P073` | A colliding imported name or alias, or a bare type name that two imported schemas declare at the same distance |
| `P074` | An `emit` block inside an imported schema |
| `P080` | A changed package or root record name |
| `P081` | A changed compatibility identifier |
| `P082` | A removed or changed struct layout, or a changed struct `@sorted_by` key |
| `P083` | A breaking change to an enum |
| `P084` | A removed, added or changed union variant |
| `P085` | A removed record or a changed section ID |
| `P086` | A changed graph attribute or record `@sorted_by` key |
| `P087` | A deleted field |
| `P088` | A field whose layout or meaning changed |
| `P089` | A new field in an epoch that was already published |
| `P090` | A changed or removed epoch |
| `P091` | A change to the set of roots |
| `P092` | A field that the other revision cannot read as zero |
| `P093` | A change to the order in which frames claim records |
| `P095` | A logical digest field ID that is shared, changed or reused for another field |
| `P096` | A deprecated field with a nonzero default when digests are generated |
