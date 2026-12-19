# Reuse buffers and scratch storage

Reuse state when one goroutine handles a sequence of frames. Keep the
output buffer separate from slices referenced by the input value. Reuse a
previous frame only after all its borrowed results are done.

## Reuse an encoder and output buffer

For repeated operations, reuse an `EventEncoder`, `EventBuilder` or
`EventDecoder`. Use `wire.WithVerifyScratch(&scratch)` to reuse verification
storage. Give each concurrent operation its own state. Call `scratch.Reset()`
between uses to clear its contents and release oversized buffers.

Pass `frame[:0]` to the next encode once nothing borrows the previous frame.
With enough output and scratch capacity, a reused encoder can write a batch
without allocating. See the [allocation measurements](../../tests/bench/README.md#buffer-reuse)
for examples.

For the [event package](../tutorials/01-read-an-event.md), the following
fragment encodes a value into a buffer you already own.

```go
var encoder event.EventEncoder
frame, err := encoder.Encode(output[:0], &message)
```

Read `frame` only after checking the error. See
[encoder and scratch lifetimes](../reference/frame-apis.md#encoding-and-reuse).

## Build into reusable storage

`EventBuilder` reuses storage for records and slices and encodes through its own
encoder. This fragment runs in the generated package's consumer,
with `data` and `buffer` already in scope.

```go
var builder event.EventBuilder
message := builder.NewEvent()
message.ID = 42
message.Payload = builder.MakeBytes(len(data))
copy(message.Payload, data)
frame, err := builder.Encode(buffer[:0], message)
```

After successful encoding, the new frame belongs to the caller and the
builder can build the next value. Its previous arena values have expired.

## Reuse a decoder

Use `view.DecodeInto(&message, &decoder)` on a verified view. Give each
goroutine its own `event.EventDecoder` and destination. `DecodeInto` reuses
the decoder's storage, and each call overwrites the results of the call
before. This lets repeated decoding run without allocations. Do not keep
values from an earlier call unless you copy them. If you need values that
last after the next decode, call `view.Decode()` or copy the fields you
need. Keep the default string mode when you release the original frame as
soon as decoding finishes. See
[decoder lifetimes](../reference/frame-apis.md#decoding).
