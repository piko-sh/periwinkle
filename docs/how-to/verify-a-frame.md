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

Use `errors.Is(err, wire.ErrLimitExceeded)` to identify a limit failure.
To apply the same limits when writing, pass `wire.WithEncodeLimits(limits)`
to `event.EncodeEvent` or `event.EventEncodeOptions(limits)` to
`event.EncodeEventWithOptions`. For a reusable encoder, call
`encoder.SetLimits(&limits)` or `event.NewEventEncoderWithLimits(&limits)`.
The encoder adds a required checksum to a full header. If verification
fails, the encoder returns an error and no frame.

Call `event.SetEventDefaultLimits(&limits)` to set a program-wide default
for `Event`. Openers and verifiers use that default when you pass `nil`.
Encoders also use it when the schema sets `verify_on_encode_default true`.
Explicit limits take precedence. Call `event.SetEventDefaultLimits(nil)`
to restore the standard defaults.

For trusted bytes, `event.OpenEventTrustedFull(buffer, nil)` returns a full
`event.EventView`. It checks the frame size, compatibility ID, directory,
slab offsets and record references. It skips checksum, UTF-8 and strict
canonical checks. For external input, use `event.OpenEvent` first and
keep the verified bytes unchanged.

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
