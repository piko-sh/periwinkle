# Zstandard and PWS1

The optional [`piko.sh/periwinkle/zstd` module](../../zstd/doc.go) compresses
complete Periwinkle frames. `zstd.New` reads and writes ordinary Zstandard
streams containing PWK1. `zstd.NewShuffled` also accepts those streams and
can write a shuffled PWS1 payload. Agree on PWS1 before sending it.
See [Compress frames with Zstandard](../how-to/compress-frames.md) for a
working round trip.

## Codec settings, limits and ownership

Pass `zstd.WithLevel(zstd.LevelFastest)` to `zstd.New` to favour encoding speed.
For small frames, you can supply shared history such as a schema's frame header
template with `zstd.WithRawDictionary`. Configure both peers with the same raw
bytes so Zstandard can match repeated header and directory bytes without sending
them in every message. The option copies the bytes, so you can reuse the
original slice.

Use `codec.MaxCompressedSize()` to limit the incoming message before buffering
it. `Decompress` rejects larger inputs. A stream may contain concatenated
Zstandard frames and skippable frames. The combined output must be exactly one
PWK1 frame within `MaxBytes` (64 MiB by default).

The decoder limits each window to 8 MiB. For a single-segment Zstandard
frame, the decoded size determines the window and may be at most 8 MiB.
A frame with an explicit window can expand past 8 MiB within the configured
frame limit.

The codec checks the PWK1 header and applies the checksum policy in both
directions. Use the generated opener to verify the schema and records.

Reuse a codec for successive messages and give each goroutine its own codec.
Both methods append to the destination and return nil bytes on failure. Keep
the destination separate from the input. Wait until all views are finished
before reusing the decoded buffer.
The codec drops scratch capacity above `WithMaxRetainedScratch` (8 MiB by
default) after shuffled compression or decompression. `Close` releases
the buffers it still holds.

## PWS1 layout

The Zstandard frame contains a `PWS1` message when any section qualifies.
Otherwise it contains the original `PWK1` bytes. A codec created with
`zstd.New` rejects `PWS1` with `wire.ErrInvalidMagic`.

The `PWS1` layout keeps the header and directory in place and changes the
first four bytes to `PWS1`. The descriptor offsets and lengths describe
the restored PWK1 frame. Within the PWS1 payload, sections follow in
directory order without the PWK1 padding. Each eligible section begins
with a mode byte. Only sections with at least eight entries qualify.

- Record tables and fixed vectors qualify when the stride is 2 to 512 bytes.
  The codec groups each byte position into a column. It can store differences
  between successive bytes, wrapping at 256. It chooses differences when
  their byte values repeat often enough to help compression.
- For string slabs with at least 16 entries and valid offsets, the codec can
  store each shared prefix length, suffix length and suffix bytes. If the
  longest string is at most 15 bytes, it packs both lengths into one byte
  per string. The longer-string path falls back to offset differences when
  its prefix encoding would take more space.
- Other eligible string slabs and all eligible blob slabs store differences
  between successive offsets. Each difference uses the original offset width
  of two or four bytes. The payload stays unchanged.

The codec checks the directory before shuffling or restoring any section.
The optional CRC32C covers the original `PWK1` bytes. With checksum verification
enabled, the codec checks the CRC32C after restoration. Use the generated opener
to verify the restored frame before reading its fields.
