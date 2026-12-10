# Go serialisation benchmark workloads

See the [published benchmark results](../../docs/reference/benchmarks.md) for the main comparison and [Run the benchmarks](../../docs/how-to/run-benchmarks.md) for setup and reproduction. The tables below cover additional workloads and settings.

## Workloads

| Workload | Contents |
| --- | --- |
| Sensor reading | One `Reading` message with integer IDs, a timestamp, a float and a Boolean. |
| Repeated text | 256 events with four service names, four operation names, latencies and statuses. |
| Distinct text | The same events with 512 distinct names of the same lengths, each a letter followed by a zero-padded decimal index. |
| Attachment | A content type and 64 KiB of seeded pseudorandom bytes. |

The main comparison reuses one input for each timed loop. These measurements
cover in-memory operations on hot data. They exclude network I/O, compression
and fixture creation. The [Go module](go.mod) pins the libraries and uses the
local Periwinkle checkout.

- **Encode** converts the same Go values into each library's representation and
  returns fresh bytes. The adapters keep no storage between calls. Libraries
  can use internal pools.
- **Decode** starts from bytes and reads every field into the same Go result
  type. Each library opens the message as described under **OpenAndReadID**.
  Cap'n Proto also checks pointers as the decoder follows them. The tests
  clear the input bytes before checking every field of the decoded result.
- **OpenAndReadID** starts from bytes. Periwinkle verifies the full frame.
  Protobuf unmarshals the message. FlatBuffers trusts the input. Cap'n Proto
  checks the framing and reads the root pointer.
- **TrustedID** starts from the same Periwinkle bytes and opens only the root
  record. The timing excludes prior verification. Compare this with FlatBuffers'
  **OpenAndReadID** when both inputs are [already trusted][verified-root].
- **ReadOpenedID** calls each generated getter with the message already open.
  This includes the cost of calling a bound method.
- **ProjectID** opens a Periwinkle section or scans Protobuf wire fields. The
  section opener checks the header, schema identity, directory and any checksum.
  The Protobuf scan skips embedded messages and reads the last top-level ID.
  Neither path verifies the whole message.
- **Verification** times Periwinkle's generated verifier separately on valid
  frames. It includes compatible and strict checks plus a compatible run with
  CRC32C. The other Go bindings have no equivalent standalone check for all
  these rules.

[verified-root]: ../../docs/reference/frame-apis.md#reading-a-verified-root

Batch encoding and decoding include conversion to and from the common Go
event type. When encoding up to 512 events, the Periwinkle adapter uses a local
array of records and FlatBuffers uses a local array of offsets. On amd64 they
use 24 KiB and 2 KiB of stack space respectively. Go's allocation metrics
count only heap storage. Larger batches allocate the arrays on the heap.
The Protobuf adapter builds a slice of messages and a slice of pointers to
them. Cap'n Proto writes events directly into the message.

In the default build the Periwinkle adapter copies the string table once
and reads events directly into the result. Keeping one name alive can retain
the entire copy. The `safe` build uses the generated decoder and converts
its events to the common type.

Raw size counts the bytes returned by each encoder. Periwinkle includes its
header and directory with the checksum field set to zero. Cap'n Proto includes
a segment table and one unpacked segment. Protobuf returns a bare message and
FlatBuffers omits the optional size prefix. No transport length or delimiter
is added.

### Numeric vectors and blob offsets

The four workloads use one blob per attachment and no numeric vectors.
To measure these operations separately, compare Periwinkle's default and
[`safe` builds](../../docs/reference/frame-apis.md) on the same CPU.

[Run this benchmark](../../docs/how-to/run-benchmarks.md#numeric-vectors-and-blob-offsets).

The vector benchmark copies `uint32` elements to and from unaligned wire bytes.
The blob benchmark checks where each blob starts and ends. Its throughput
counts only the offset table because verification skips the payload bytes.

## Compact sensor readings

The four-format comparison uses Periwinkle's default directory. The separate
[compact root](../../docs/reference/pwk1.md#compact-roots) benchmark uses the same
sensor reading and precomputed `wire.EncodeOptions` with and without a directory.
The size test also checks a compact reading with a short header. A short header
also removes 24 bytes from multi-section frames.

| Sensor reading | Raw bytes | Zstd bytes |
| --- | ---: | ---: |
| Default directory | 96 | 101 |
| Compact root | 80 | 93 |
| Compact root + short header | 56 | 69 |

Zstd adds 13 bytes to each compact reading. The size check and timing comparison cover the same reading.

[Run this benchmark](../../docs/how-to/run-benchmarks.md#compact-sensor-readings).

## How name reuse affects wire size

Each of the 256 events has a service name and an operation name. Periwinkle
uses 67 fewer bytes than Protobuf at 24 distinct names and five more at 32.
The test varies the number of distinct names and keeps their lengths fixed.
Sizes are in bytes.

| Distinct names | Periwinkle | Protobuf | FlatBuffers | Cap'n Proto |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 6,328 | 6,531 | 7,352 | 13,352 |
| 16 | 6,400 | 6,531 | 7,472 | 13,352 |
| 24 | 6,464 | 6,531 | 7,568 | 13,352 |
| 32 | 6,536 | 6,531 | 7,680 | 13,352 |
| 64 | 6,808 | 6,531 | 8,128 | 13,352 |
| 128 | 7,352 | 6,531 | 9,024 | 13,352 |
| 256 | 8,440 | 6,531 | 10,816 | 13,352 |
| 512 | 10,616 | 6,531 | 14,400 | 13,352 |

Protobuf writes each name inline with a one-byte tag and a one-byte length
for these short strings. Periwinkle stores each distinct name once. Each use
costs a four-byte reference. When the slab payload fits in 65,535 bytes, the
table uses two-byte offsets. Larger payloads use four-byte offsets.
The table stores one offset per distinct name and a final offset marking the end.

With 512 distinct names, both formats carry the same text. String references
and 16-bit offsets account for 2,050 of Periwinkle's 4,085 extra bytes.
Each `Event` has four bytes of padding after its `uint32` status field.
Across 256 events, that adds 1,024 bytes.

| Bytes in the distinct batch | Periwinkle | Protobuf |
| --- | ---: | ---: |
| UTF-8 text | 3,328 | 3,328 |
| String references and offsets or tags and lengths | 3,074 | 1,024 |
| Latency and status fields, including any tags | 3,072 | 1,664 |
| Per-record alignment padding (4 B per `Event`) | 1,024 | 0 |
| Batch ID, framing and section alignment padding | 118 | 515 |
| Total | 10,616 | 6,531 |

Periwinkle's fixed-width records let a reader jump directly to an event.
Protobuf uses variable-length integers, so small numbers cost fewer bytes.
Longer repeated names save more bytes per reference in Periwinkle. Both
factors affect where the size advantage shifts.

[Run this benchmark](../../docs/how-to/run-benchmarks.md#name-reuse).

## Buffer reuse

These measurements use generated Go values for encoding and an already verified
view for decoding. They exclude conversion to the common Go types in the
four-format comparison. Each cell shows **allocated B/op / allocs/op** for the
default Linux/amd64 build with Go 1.27.1. The reuse columns exclude memory
already held by the warmed encoder, decoder and destination buffers.

| Workload | Fresh encode | Reuse buffer | Reuse encoder | Reuse both |
| --- | ---: | ---: | ---: | ---: |
| Sensor reading | 96 / 1 | 0 / 0 | 96 / 1 | 0 / 0 |
| Repeated text | 6,528 / 1 | 0 / 0 | 6,528 / 1 | 0 / 0 |
| Distinct text | 43,648 / 2 | 32,768 / 1 | 10,880 / 1 | 0 / 0 |
| Attachment | 73,728 / 1 | 0 / 0 | 73,728 / 1 | 0 / 0 |

Reuse the encoder alone when each caller needs to keep its own frame. The
encoder retains scratch space for distinct names. Once the previous frame is
no longer in use, pass `frame[:0]` to reuse the output buffer too. Encoding
still writes the entire frame.

For these 256-event batches, a fresh encoder holds 16 distinct names without
allocating a separate string table. The 17th distinct name triggers one
32 KiB allocation with room for all 512 names.

| Workload | Fresh decode | Copy, same text | Copy, changed text | Pin |
| --- | ---: | ---: | ---: | ---: |
| Sensor reading | 0 / 0 | 0 / 0 | - | 0 / 0 |
| Repeated text | 13,632 / 2 | 0 / 0 | 64 / 1 | 0 / 0 |
| Distinct text | 17,024 / 2 | 0 / 0 | 3,456 / 1 | 0 / 0 |
| Attachment | 65,560 / 2 | 0 / 0 | 24 / 1 | 0 / 0 |

The copy and pin columns use `DecodeInto` with a warmed decoder and destination.
The next decode or reset can overwrite the result. With `wire.CopyStrings`, the
decoder copies blobs on every call and reuses its copy of unchanged string data.
The changed-text case alternates two frames of the same length. Changing one
service name or the attachment's content type requires a new copy of the string
data. The sensor reading has no strings.

`wire.PinStrings` borrows strings and blobs, so keep the frame unchanged while
using them. The `safe` build copies strings and can reuse that copy. Blobs
still borrow the frame in the `safe` build.

[Run this benchmark](../../docs/how-to/run-benchmarks.md#buffer-reuse).

## FlatBuffers string sharing

The main comparison uses `CreateSharedString` for both batches. Sharing reduces
the repeated batch to 7,352 bytes. When all names differ, the lookup table
costs time and memory without saving bytes.

`BenchmarkFlatBuffersUnshared` uses `CreateString` with the same initial builder
capacity. Encode shows **ns/op / allocated B/op / allocs/op**.

| Workload | Wire bytes | Encode |
| --- | ---: | ---: |
| Repeated text | 14,400 | 22,640 / 18,512 / 3 |
| Distinct text | 14,400 | 22,356 / 18,512 / 3 |

## Reusing attachment buffers

`BenchmarkAttachmentEncodeReuse` gives each library an output buffer sized for
its encoded message. Two untimed calls warm up the encoder or builder and check
the bytes against a fresh encode. Each timed call writes the same 64 KiB attachment
into a single contiguous buffer. Finish using the bytes before the next call.

Each cell shows **ns/op / allocated B/op / allocs/op**. The reuse columns exclude
memory retained between calls.

| Format | Fresh encode | Reused encode |
| --- | ---: | ---: |
| Periwinkle | 8,272 / 73,728 / 1 | 1,902 / 0 / 0 |
| Protobuf | 9,740 / 73,824 / 2 | 1,344 / 0 / 0 |
| FlatBuffers | 9,864 / 73,808 / 3 | 1,474 / 0 / 0 |
| Cap'n Proto | 14,528 / 73,833 / 2 | 5,572 / 24 / 1 |

Periwinkle reuses an encoder and byte slice. Protobuf reuses a message and calls
`MarshalAppend`. FlatBuffers resets its builder. Cap'n Proto resets its message
and streams the header and segment into a reusable buffer. These timings include
that copy.

`BenchmarkAttachmentDecodeReuse` starts from encoded bytes on every call. After
two warm-up calls, the benchmark alternates two 64 KiB attachments with different
IDs and payloads. The content type either stays the same or changes between two
24-byte strings. The fresh column uses the single input from the main comparison.

| Format | Fresh decode | Reuse, same type | Reuse, changed type |
| --- | ---: | ---: | ---: |
| Periwinkle | 8,176 / 65,560 / 2 | 1,604 / 0 / 0 | 1,646 / 24 / 1 |
| Protobuf | 8,158 / 65,656 / 3 | 7,177 / 65,560 / 2 | 7,075 / 65,560 / 2 |
| FlatBuffers | 7,840 / 65,560 / 2 | 1,393 / 0 / 0 | 1,427 / 24 / 1 |
| Cap'n Proto | 8,415 / 65,691 / 4 | 1,781 / 128 / 2 | 1,806 / 152 / 3 |

Periwinkle verifies each frame and calls `DecodeInto` in copy mode. Protobuf
unmarshals into the same message. The FlatBuffers and Cap'n Proto adapters copy
the payload into reusable storage and keep the previous string when it matches.
All four results survive changes to the input frame. Finish using each result
before the next decode.

To reuse Periwinkle storage, keep the frame, decoder and destination across calls.
The inputs must stay separate from the space used for the frame.

```go
var frame []byte
var decoder pwkmessage.AttachmentDecoder
var output pwkmessage.Attachment
limits := wire.DefaultVerifyLimits()
for i := range inputs {
    var err error
    frame, err = pwkmessage.EncodeAttachment(frame[:0], &inputs[i])
    if err != nil {
        return err
    }
    view, err := pwkmessage.OpenAttachment(frame, &limits)
    if err != nil {
        return err
    }
    view.DecodeInto(&output, &decoder)
    consume(output)
}
```

If you only need to read the fields, use `view.ID()`, `view.ContentTypeBytes()`
and `view.Data()` directly. The slices borrow the frame, so finish reading them
before reusing the buffer.

### Growing attachments

`BenchmarkAttachmentGrowth` measures 64 Periwinkle attachments. Payloads
start at 64 KiB and grow by one byte per message. The content type stays the
same. Fresh calls allocate storage for every message. Reused buffers start
empty at the beginning of each batch. Both decode paths verify every frame.

Each cell shows **ns / allocated bytes / allocations for the whole batch**.

| Format | Fresh encode | Reused encode | Fresh decode | Reused decode |
| --- | ---: | ---: | ---: | ---: |
| Periwinkle | 352,396 / 4,718,592 / 64 | 132,460 / 73,728 / 1 | 431,218 / 4,711,936 / 128 | 160,255 / 155,672 / 3 |

The reused decoder allocated once for the content type and twice for the
payload. The larger buffer held every subsequent payload. Calling `Reset`
drops the large buffer.

[Run this benchmark](../../docs/how-to/run-benchmarks.md#growing-attachments).

## Compressed sizes

To reproduce both [wire-size columns](../../docs/reference/benchmarks.md#exact-results) without
running the timing suite, measure each message once.

[Run this benchmark](../../docs/how-to/run-benchmarks.md#compressed-sizes).

`wire-B` counts the raw message. `zstd-B` includes the entire Zstandard frame,
even when compression makes the message larger. Each format uses the same
`github.com/klauspost/compress/zstd` encoder at the default level with one
worker, an 8 MiB window and no dictionary. Each message starts a new frame.
With more than one iteration, `BenchmarkWireSize` also times compression of
the encoded message with a reusable output buffer.

The benchmark checks that decompression restores every byte. It also compares
the compressed Periwinkle bytes with the [optional Zstandard codec][zstd].
The report checks the raw size against the timed encode and rejects sizes
that change between runs.

[zstd]: ../../docs/how-to/compress-frames.md

### Periwinkle byte shuffling

[Shuffling](../../docs/how-to/compress-frames.md#shuffled-batches) groups bytes from the same
position in each record. The codec can store differences between successive
bytes in each column. For short sorted strings, it can pack the shared prefix
length and the remaining length into one byte. Compared with plain Zstd,
repeated text shrank by 75% and distinct text by 86%. The reading and
attachment had no eligible sections, so their sizes stayed the same.

| Workload | Plain Zstd bytes | Shuffled Zstd bytes |
| --- | ---: | ---: |
| Sensor reading | 101 | 101 |
| Repeated text | 1,072 | 263 |
| Distinct text | 3,738 | 522 |
| Attachment | 65,702 | 65,702 |

Measure compression and decompression separately with a warmed codec and
reusable output buffers. Both start from encoded data. Decompression
restores the original frame and checks its header. The timings exclude
schema verification and decoding into Go values.

[Run this benchmark](../../docs/how-to/run-benchmarks.md#periwinkle-byte-shuffling).

### Gzip and Cap'n Proto packing

The following check also measures the default Go gzip level on a single
message and Cap'n Proto packing alone. It verifies every round trip.

[Run this benchmark](../../docs/how-to/run-benchmarks.md#gzip-and-capn-proto-packing).

| Workload | Periwinkle gzip | Protobuf gzip | FlatBuffers gzip | Cap'n Proto gzip | Cap'n Proto packed |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sensor reading | 121 | 50 | 81 | 73 | 23 |
| Repeated text | 1,446 | 1,590 | 3,251 | 2,809 | 7,456 |
| Distinct text | 4,525 | 2,164 | 3,834 | 3,573 | 7,456 |
| Attachment | 65,718 | 65,600 | 65,646 | 65,638 | 65,644 |

Gzip shrinks both batches and expands the reading and random attachment.

## Regenerate the bindings

[Regenerate the benchmark bindings](../../docs/how-to/run-benchmarks.md#regenerate-the-bindings).
