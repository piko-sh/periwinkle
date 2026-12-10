# Periwinkle

Periwinkle generates Go code for writing and reading binary messages. Give it
a `.pwk` schema and it generates an encoder, a verifier and typed views for
the records you describe.

A replay service can verify an event frame, read its ID to route it, and forward
the original bytes. The view reads fields from that same buffer. Keep the
buffer unchanged while the view is in use. Use `Decode` when you need a Go
value you can keep or edit independently.

Periwinkle stores repeated strings once per frame and arranges records so
supported CPUs can verify several fields at a time. The generated runtime uses
the Go standard library. An optional [Zstandard module](docs/reference/compression.md)
compresses complete frames for storage or transport.

## Getting started

Use Go 1.27 or later. Work through the event example to see how a schema
becomes a Go package.

- <a name="installation"></a>[Install Periwinkle](docs/get-started/install.md)
- <a name="generate-the-package"></a>[Generate the package](docs/tutorials/01-read-an-event.md#generate-the-package)
- <a name="write-and-read-an-event"></a>[Write and read an event](docs/tutorials/01-read-an-event.md#write-and-read-an-event)

## Usage

- <a name="check-generated-files"></a>[Check generated files](docs/how-to/check-generated-files.md)
- <a name="generate-less-code"></a>[Generate less code](docs/how-to/choose-generated-apis.md)
- <a name="change-a-schema"></a>[Change a schema](docs/how-to/change-a-schema.md)
- <a name="digest-a-value"></a>[Digest a value](docs/how-to/compare-digests.md)
- <a name="compress-a-frame-for-transport"></a>[Compress a frame for transport](docs/how-to/compress-frames.md)
- <a name="inspect-a-stored-frame"></a>[Inspect a stored frame](docs/how-to/inspect-a-frame.md)
- <a name="generate-from-go"></a>[Generate from Go](docs/how-to/generate-from-go.md)

## Benchmarks

These charts compare four Go serialisation libraries on a sensor reading,
two event batches and a 64 KiB attachment. The open-and-read measurements
include different verification work for each library. See the
[published results and methodology](docs/reference/benchmarks.md) for the
build, hardware, exact values and work included in each operation.

![Raw and Zstandard bytes per message.](docs/benchmarks/wire-size.svg)

![Median wall time in nanoseconds per operation.](docs/benchmarks/wall-time.svg)

![Heap allocations and bytes per operation.](docs/benchmarks/heap-allocations.svg)

- <a name="exact-results"></a>[Exact results](docs/reference/benchmarks.md#exact-results)
- <a name="verification"></a>[Verification timings](docs/reference/benchmarks.md#verification)
- <a name="reading-only-the-id"></a>[Reading only the ID](docs/reference/benchmarks.md#reading-only-the-id)
- <a name="reusing-buffers"></a>[Reusing buffers](docs/reference/benchmarks.md#reusing-buffers)

## Documentation

- [Tutorials](docs/tutorials/index.md) teach the workflow with a small event project.
- [How-to guides](docs/how-to/index.md) show how to complete a specific task.
- [Reference](docs/reference/index.md) covers syntax, APIs, formats and limits.
- [Explanation](docs/explanation/index.md) covers design choices and their costs.

## Licence

Periwinkle is distributed under the [Apache Licence 2.0](LICENSE).
