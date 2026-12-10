# Run the benchmarks

From the Periwinkle checkout, run the correctness tests and a quick comparison
with Go 1.27 or later. The generated Go bindings are included.

```sh
GOWORK=off go -C tests/bench test ./...
GOWORK=off go -C tests/bench test -run '^$' -bench . -benchmem -benchtime=350ms -cpu=1
```

To reproduce the [published results](../reference/benchmarks.md#exact-results), run eight rounds
with a target of 250 ms per sample. The script rotates the order so each library
runs first and last twice. It measures [wire sizes](../../tests/bench/README.md#compressed-sizes) separately.

On Linux, choose an available logical CPU for `taskset`. Omit `taskset -c 12`
to run without pinning.

```sh
BENCH_TIME=250ms taskset -c 12 bash tests/bench/run.sh > results.txt
GOWORK=off go -C tests/bench run ./cmd/report < results.txt
```

The report prints the comparison, verification and ID tables, plus the results
for unshared FlatBuffers strings, reusable buffers and growing attachments. Run
`GOWORK=off go -C tests/bench run ./cmd/plot` to draw the SVG charts from the
comparison and ID tables in the results reference and the
[attachment tables](../../tests/bench/README.md#reusing-attachment-buffers) in the workload page. The fresh attachment
results must agree across the results and workload pages.

Use `benchstat results.txt` to check how much the timings varied. If the spread
is large enough to change which format looks faster, repeat the full comparison
on an idle machine.

The published timings come from one run on a shared machine. See the
[exact results](../reference/benchmarks.md#exact-results) for the hardware and Go version.

## Run a workload

Run these commands from the checkout root. Use the [workload descriptions](../../tests/bench/README.md#workloads) to choose the operation you want to measure.

### Numeric vectors and blob offsets

```sh
bench='^Benchmark(ScalarVector|VerifyBlobSlab)$'
GOWORK=off go test ./wire -run '^$' -bench "$bench" -benchmem -cpu=1
GOWORK=off go test ./wire -tags safe -run '^$' -bench "$bench" -benchmem -cpu=1
```

### Compact sensor readings

```sh
GOWORK=off go -C tests/bench test -v -run '^TestCompactReading$' \
    -bench '^BenchmarkCompactRoot$' -benchmem -cpu=1
```

### Name reuse

```sh
GOWORK=off go -C tests/bench test -run '^TestBatchWireSizes$' -v
```

### Buffer reuse

```sh
GOWORK=off go -C tests/bench test -run '^$' \
    -bench '^BenchmarkPeriwinkleReuse$' -benchmem -cpu=1
```

### Growing attachments

```sh
GOWORK=off go -C tests/bench test -run '^$' \
    -bench '^BenchmarkAttachmentGrowth$' -benchmem -cpu=1
```

### Compressed sizes

```sh
GOWORK=off go -C tests/bench test -run '^$' -bench '^BenchmarkWireSize$' \
    -benchtime=1x -cpu=1
```

### Periwinkle byte shuffling

```sh
GOWORK=off go -C tests/bench test -run '^$' -bench '^BenchmarkPeriwinkleZstd$' \
    -benchmem -cpu=1
```

### Gzip and Cap'n Proto packing

```sh
GOWORK=off go -C tests/bench test -run '^TestCompressedSizes$' -v
```

## Regenerate the bindings

To change the schemas, put
[`protoc` 30.2](https://protobuf.dev/getting-started/gotutorial/),
[`flatc` 25.2.10](https://flatbuffers.dev/languages/go/) and
[`capnp` 1.5.0](https://capnproto.org/install) on your `PATH`. The script builds
the Go plugins from the versions pinned in [go.mod](../../tests/bench/go.mod) and uses the
Periwinkle generator from the same checkout.

```sh
GOWORK=off go -C tests/bench generate
```
