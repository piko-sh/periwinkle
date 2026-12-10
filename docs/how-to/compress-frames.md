# Compress frames with Zstandard

The optional `piko.sh/periwinkle/zstd` module compresses a complete frame for
storage or transport. The PWK1 bytes stay the same after decompression. Agree on
the encoding with the receiver, for example with `Content-Encoding: zstd` over
HTTP. Small messages and incompressible data can grow.

In the [event example](../tutorials/01-read-an-event.md#write-and-read-an-event), import
`"piko.sh/periwinkle/wire"` and `"piko.sh/periwinkle/zstd"`. Run
`go mod edit -replace=piko.sh/periwinkle/zstd=../periwinkle/zstd` to use the
local checkout. Replace the `OpenEvent` call and its error check with this
fragment. Keep the file read and the final `fmt.Println`.

```go
limits := wire.DefaultVerifyLimits(wire.WithMaxBytes(4 << 20))
codec, err := zstd.New(&limits)
if err != nil {
	log.Fatal(err)
}
defer codec.Close()

compressed, err := codec.Compress(nil, buffer)
if err != nil {
	log.Fatal(err)
}
decoded, err := codec.Decompress(nil, compressed)
if err != nil {
	log.Fatal(err)
}
view, err := event.OpenEvent(decoded, &limits)
if err != nil {
	log.Fatal(err)
}
```

Run `go mod tidy` and `go run .`. The output should still read `42 started`.
Use `codec.MaxCompressedSize()` to bound the incoming message before
buffering it, and use the generated opener to verify the restored records.

Reuse a codec across messages and give each concurrent worker its own.
When reusing a destination, keep it separate from the input and finish
reading any borrowed views first.

## Choose settings for both peers

Pass `zstd.WithLevel(zstd.LevelFastest)` to favour encoding speed. With
`zstd.WithRawDictionary`, configure both peers with the same shared bytes,
such as the schema's header template.

## Shuffled batches

Use `zstd.NewShuffled(&limits)` in place of `zstd.New(&limits)` on both ends to
compress batches with many similar records. The codec accepts ordinary Zstd
messages too. A standard Zstd decoder alone cannot restore a shuffled message.
Agree on this mode with the receiver before sending one.

Shuffling groups bytes from the same position in each record. This can help
Zstandard compress similar records, but some messages grow or take longer
to decompress. Compare [the two modes][modes] on representative data with
your checksum settings. The codec can retain scratch storage between calls.

[modes]: ../../tests/bench/README.md#periwinkle-byte-shuffling

See the [compression reference](../reference/compression.md) for backing buffer, framing, limit and PWS1 details.
