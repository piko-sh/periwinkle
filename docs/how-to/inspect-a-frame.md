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

Generate JSON helpers and open an event as a JSON envelope.

```sh
periwinkle generate --out event --emit-json-inspect event.pwk
```

In your Go program, call `event.InspectEventJSON(buffer, nil)` with the
frame bytes. Check the error before reading the returned JSON. Enable
the same feature from Go with `periwinkle.WithEmitJSONInspect(true)`.

Use the [JSON inspection contract](../reference/frame-apis.md#json-inspection)
to choose limits or append the result to a buffer.
