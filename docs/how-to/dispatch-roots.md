# Dispatch frames with several roots

Read the root kind first when one endpoint accepts several frame types. Then verify and open the matching root before using its fields.

For a schema with [several roots](../reference/schema-language.md#several-roots), use
`Peek<Schema>Root(buffer)` to choose the right opener. Compare the returned section
ID with the generated `<Schema>RootKind<Root>` constants.

The lookup checks the header in constant time using the v1 limits of
`wire.MaxWireBytesV1` bytes and 65,535 sections. The matching `Open<Root>` call
applies your limits and verifies the body.

```go
kind, err := PeekTelemetryRoot(buffer)
if err != nil {
	return err
}
switch kind {
case TelemetryRootKindTelemetryBatch:
	batch, err := OpenTelemetryBatch(buffer, &limits)
	// ...
case TelemetryRootKindIngestAck:
	ack, err := OpenIngestAck(buffer, &limits)
	// ...
}
```

Opening or verifying a frame as the wrong root returns `wire.ErrInvalidDirectory`.
Strict verification rejects an unreachable section with `wire.ErrNonCanonical`.
Compatible readers skip unreachable sections. One `ExpectedSchemaFingerprint` and one
`ExpectedSchemaCompatibilityID` cover all roots. Lineages support one root per revision.

See [several roots in the schema language](../reference/schema-language.md#several-roots).
