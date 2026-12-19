# Verify incoming frames

Send incoming bytes to the generated opener for the expected root. It
checks the frame and returns a view only after the records pass verification.

For the [event project](../tutorials/01-read-an-event.md), call
`event.OpenEvent(buffer, nil)` to use the defaults. Handle its error
before accessing any fields. If you only need to validate the buffer,
use `event.VerifyEvent`. For the location of the first failed check, use
`event.VerifyEventDetailed`.

## Set verification limits

Choose limits that suit a message and the work you can spend on it. This
fragment opens an event of up to 8 MiB and allows 64 nodes on a tree or
DAG path. Import `piko.sh/periwinkle/wire` alongside the event package.

```go
limits := wire.DefaultVerifyLimits(
	wire.WithMaxBytes(8 << 20),
	wire.WithMaxDepth(64),
)
view, err := event.OpenEvent(buffer, &limits)
```

Check for `wire.ErrLimitExceeded` with `errors.Is` if your service reports
limit failures separately. To apply the same limits when writing, pass
`wire.WithEncodeLimits(limits)` or `event.EventEncodeOptions(limits)` to
`event.EncodeEvent`. To set them once on a reusable encoder, call
`encoder.SetLimits(&limits)` or `event.NewEventEncoderWithLimits(&limits)`.
The encoder returns an error and no frame when a limit is broken.

Some bytes are already trusted, such as a bundle embedded at build time or a
frame that your program wrote itself and did not change.
`event.OpenEventTrustedFull(buffer)` returns a full `event.EventView` for
them. It checks the header, directory, slab tables and record references, so
a damaged frame returns an error. It skips the checksum, UTF-8 and strict
canonical checks. Do not pass bytes from outside your program to
`OpenEventTrustedFull` unless `OpenEvent` has already accepted them.

## Match the reader's policy to the writer

Keep compatible mode to read older or newer compatible schema revisions.
Use `wire.WithStrictCanonical()` when your reader requires a canonical
full-header frame with a directory. Select the matching strict compact
or short-header option for those layouts. When both peers require a
CRC32C, encode with `wire.WithChecksum(true)` and verify with
`wire.WithRequireChecksum(true)`.

Use `wire.WithRequireFingerprint()` to require an exact schema
fingerprint while keeping compatible layout checks. A short header omits
the fingerprint, so this policy rejects it. To open a salted frame in the
event project, compute `identity := event.NewEventIdentity(salt)` and call
`event.OpenEventWithIdentity(buffer, &limits, identity)` with the same salt
the writer used.

See [frame verification](../reference/frame-apis.md#verification) for the
exact choices, [resource limits](../reference/resource-limits.md#frame-verification)
for defaults, and the [PWK1 layout](../reference/pwk1.md) for field offsets.
