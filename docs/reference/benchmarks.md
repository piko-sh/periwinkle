# Go serialisation benchmark results

See the [charts](../../README.md#benchmarks), the [benchmark workloads](../../tests/bench/README.md#workloads), and [Run the benchmarks](../how-to/run-benchmarks.md).

The four workloads use three message types. **Sensor reading** is one small
message with a timestamp, a measured value, two IDs and a flag. **Repeated text**
and **Distinct text** each contain 256 events. **Attachment** carries 64 KiB of
pseudorandom bytes.

Periwinkle encoded and decoded the repeated text batch fastest. Sharing eight
names also gave it the smallest message at 6,328 bytes. With 512 distinct names,
Periwinkle still decoded fastest. The frame grew to 10,616 bytes despite
using two-byte string offsets and 16-byte directory entries.

Protobuf used 6,531 bytes for either batch. For distinct names, Periwinkle and
Protobuf had nearly identical median encode times. FlatBuffers encoded that batch
fastest with [string sharing disabled](../../tests/bench/README.md#flatbuffers-string-sharing).
See [how name reuse affects wire size][name-reuse] for the crossover.

[name-reuse]: ../../tests/bench/README.md#how-name-reuse-affects-wire-size

A sensor reading takes 96 bytes by default. The frame includes a 48-byte header,
a 16-byte directory entry and a 32-byte record. A
[compact root](pwk1.md#compact-roots) removes the directory entry,
bringing the frame to 80 bytes. If both peers also
support [short headers](pwk1.md#short-headers), the frame takes 56 bytes.
Short headers also save 24 bytes on frames with multiple sections.
[Batching 16 readings](../how-to/batch-readings.md)
reduces the average to 37.5 bytes per reading. For the 64 KiB attachment,
Periwinkle used 118 more bytes than Protobuf.

**Raw** counts the bytes returned by each encoder. **Zstd** counts the same
message compressed independently with [Zstandard][compressed-sizes]. Both
exclude transport headers. Repeated text compressed to 1,072 bytes in
Periwinkle and 1,086 in Protobuf. Distinct text took 3,738 bytes in Periwinkle
and 2,057 in Protobuf. Compression made the random attachment larger in
every format.

The chart uses the same Zstd settings for all four formats. In a
[separate Periwinkle comparison][shuffled-sizes], shuffling before compression
reduced repeated text to 263 bytes and distinct text to 522 bytes.

[compressed-sizes]: ../../tests/bench/README.md#compressed-sizes
[shuffled-sizes]: ../../tests/bench/README.md#periwinkle-byte-shuffling

**Fresh encode** returns a new byte slice. **Fresh decode** reads every field
into Go values that remain valid after the input buffer is reused. The charts
also compare fresh and reused buffers for one 64 KiB attachment and a batch
of 64 growing attachments. Reused decoders copy each payload on every call.

**Open + ID** reads just the ID from bytes. **Opened ID** times a bound getter
after the message is open. At this scale, the call itself takes much of the time.

For **Open + ID**, Periwinkle verifies the whole frame and Protobuf parses
the whole message. FlatBuffers trusts the input. Cap'n Proto checks the framing
and the pointers it follows. **Trusted ID** compares Periwinkle and FlatBuffers
on [already verified bytes](#reading-only-the-id).

## Exact results

The operation columns show **ns/op / allocated B/op / allocs/op** for the
uncompressed messages. Size measurements run separately. Each timing median
comes from eight rounds with a target of 250 ms per sample. The order of the
formats rotated each round. All formats ran on an 11th Gen Intel Core i7-11800H
with Linux/amd64 and Go 1.27.1. Periwinkle used its default build with AVX-512BW
available. The available CPU instructions and build tags affect verification
work, so use these numbers for the measured build and machine.

Treat close timings as ties. For example, the four median decode times for
the 64 KiB attachment ranged from 7,840 to 8,415 ns/op. See
[Run the benchmarks](../how-to/run-benchmarks.md) to reproduce the comparison.

| Workload | Format | Raw bytes | Zstd bytes | Encode | Decode | Open + ID | Opened ID |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Sensor reading | Periwinkle | 96 | 101 | 55.0 / 96 / 1 | 15.2 / 0 / 0 | 6.51 / 0 / 0 | 1.67 / 0 / 0 |
| Sensor reading | Protobuf | 25 | 38 | 175 / 112 / 2 | 164 / 80 / 1 | 159 / 80 / 1 | 1.92 / 0 / 0 |
| Sensor reading | FlatBuffers | 56 | 69 | 264 / 344 / 5 | 30.4 / 0 / 0 | 7.24 / 0 / 0 | 6.01 / 0 / 0 |
| Sensor reading | Cap'n Proto | 48 | 56 | 318 / 128 / 2 | 303 / 128 / 2 | 266 / 128 / 2 | 7.02 / 0 / 0 |
| Repeated text | Periwinkle | 6,328 | 1,072 | 8,036 / 6,528 / 1 | 5,984 / 13,648 / 2 | 236 / 0 / 0 | 1.46 / 0 / 0 |
| Repeated text | Protobuf | 6,531 | 1,086 | 33,712 / 33,744 / 4 | 56,176 / 46,792 / 779 | 50,762 / 33,224 / 778 | 1.67 / 0 / 0 |
| Repeated text | FlatBuffers | 7,352 | 3,125 | 23,666 / 18,768 / 5 | 21,710 / 17,664 / 513 | 7.23 / 0 / 0 | 6.02 / 0 / 0 |
| Repeated text | Cap'n Proto | 13,352 | 2,454 | 52,056 / 13,654 / 2 | 49,394 / 17,792 / 515 | 272 / 128 / 2 | 7.02 / 0 / 0 |
| Distinct text | Periwinkle | 10,616 | 3,738 | 33,422 / 43,648 / 2 | 8,912 / 18,432 / 2 | 1,769 / 0 / 0 | 1.46 / 0 / 0 |
| Distinct text | Protobuf | 6,531 | 2,057 | 33,362 / 33,744 / 4 | 55,826 / 46,792 / 779 | 50,836 / 33,224 / 778 | 1.67 / 0 / 0 |
| Distinct text | FlatBuffers | 14,400 | 3,518 | 71,652 / 72,920 / 20 | 21,830 / 17,664 / 513 | 7.25 / 0 / 0 | 6.00 / 0 / 0 |
| Distinct text | Cap'n Proto | 13,352 | 2,842 | 52,058 / 13,654 / 2 | 49,192 / 17,792 / 515 | 272 / 128 / 2 | 7.01 / 0 / 0 |
| Attachment | Periwinkle | 65,688 | 65,702 | 8,272 / 73,728 / 1 | 8,176 / 65,560 / 2 | 150 / 0 / 0 | 1.44 / 0 / 0 |
| Attachment | Protobuf | 65,570 | 65,584 | 9,740 / 73,824 / 2 | 8,158 / 65,656 / 3 | 8,088 / 65,656 / 3 | 1.67 / 0 / 0 |
| Attachment | FlatBuffers | 65,616 | 65,630 | 9,864 / 73,808 / 3 | 7,840 / 65,560 / 2 | 7.28 / 0 / 0 | 6.00 / 0 / 0 |
| Attachment | Cap'n Proto | 65,608 | 65,622 | 14,528 / 73,833 / 2 | 8,415 / 65,691 / 4 | 275 / 128 / 2 | 7.04 / 0 / 0 |

## Verification

These times in **ns/op** measure Periwinkle's generated verifier on valid frames.
Compatible mode accepts append-only changes with the same compatibility ID.
Strict mode checks the exact schema and canonical encoding. The CRC32C column
requires and checks a checksum in compatible mode. All three modes reported
`0 B/op` and `0 allocs/op` on these inputs.
The other Go APIs in this comparison perform different checks while reading.

| Workload | Compatible | Strict | Compatible + CRC32C |
| --- | ---: | ---: | ---: |
| Sensor reading | 5.58 | 26.2 | 47.6 |
| Repeated text | 214 | 276 | 483 |
| Distinct text | 1,736 | 2,240 | 2,124 |
| Attachment | 128 | 148 | 2,389 |

## Reading only the ID

The **trusted** columns start from bytes and exclude prior verification.
Periwinkle calls `Open<Root>Trusted` and then reads the ID from the root record.
FlatBuffers uses the same call as **Open + ID**. For input from an untrusted
source, [verify the frame first](frame-apis.md#reading-a-verified-root) and
keep those bytes unchanged. If you still have the verified view, use its
getter directly.

The **section** opener checks Periwinkle's header, schema identity, directory
and any checksum. The Protobuf **wire scan** skips nested messages and reads
the last top-level ID. Neither verifies the entire message. All four paths
reported `0 B/op` and `0 allocs/op`. Times are in **ns/op**.

| Workload | Periwinkle trusted | FlatBuffers trusted | Periwinkle section | Protobuf wire scan |
| --- | ---: | ---: | ---: | ---: |
| Sensor reading | 7.14 | 7.24 | 80.6 | 37.9 |
| Repeated text | 8.37 | 7.23 | 122 | 2,208 |
| Distinct text | 8.30 | 7.25 | 124 | 2,202 |
| Attachment | 8.38 | 7.28 | 126 | 27.0 |

## Reusing buffers

Periwinkle encoded all four workloads without allocating once the encoder and
output buffer were warm. A fresh 64 KiB attachment encode allocates once for
the frame. A fresh decode allocates once for the writable payload and once
for the content type.

With a reusable frame and decoder, Periwinkle can **encode, verify and decode
the attachment without allocating**. The ID and payload can change on every
call. The buffers must be large enough and the content type must stay the same.
Changing the 24-byte content type adds one string allocation in copy mode.

When the payload grows, the decoder can reserve extra space for later calls.
Across [64 growing attachments](../../tests/bench/README.md#growing-attachments),
buffer reuse cut total allocations from 64 to 1 for encoding and from 128
to 3 for verified decoding.

See [reusing attachment buffers][attachment-reuse] for the four-format comparison
and [buffer reuse][reuse] for all four Periwinkle workloads.

[attachment-reuse]: ../../tests/bench/README.md#reusing-attachment-buffers
[reuse]: ../../tests/bench/README.md#buffer-reuse

See [Run the benchmarks](../how-to/run-benchmarks.md) for reproduction
commands and the workload page for [gzip and Cap'n Proto packing results][packed-sizes].

[packed-sizes]: ../../tests/bench/README.md#gzip-and-capn-proto-packing
