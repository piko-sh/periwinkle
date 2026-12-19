# Inspect a stored frame

From the [event project](../tutorials/01-read-an-event.md), use the frame
saved as `event.pwkbin` and the matching schema.

```sh
periwinkle inspect --schema event.pwk event.pwkbin
```

Look for `structure: OK` after the header and directory listing. The command
checks framing and slabs. A generated opener or verifier checks the
record fields and references as well. For the exact checks and supported
options, see [inspect](../reference/cli.md#inspect).

## JSON inspection

The CLI can print a frame as JSON. It needs the schema, but no generated
code and no Go toolchain:

```sh
periwinkle inspect --schema event.pwk --json event.pwkbin
```

If the structure checks fail, the command prints the finding and exits with
status 1. The JSON mode checks values against the schema, but not sort
order, DAG sharing or canonical floats.

In Go, call `periwinkle.InspectJSON(parsedSchema, buffer, nil, 0)` with a
parsed schema. For frequent use, generate JSON helpers instead:

```sh
periwinkle generate --out event --emit-json-inspect event.pwk
```

In your Go program, call `event.InspectEventJSON(buffer, nil)` with the
frame bytes. Check the error before reading the returned JSON. Enable
the same feature from Go with `periwinkle.WithEmitJSONInspect(true)`.

Use the [JSON inspection contract](../reference/frame-apis.md#json-inspection)
to choose limits or append the result to a buffer.
