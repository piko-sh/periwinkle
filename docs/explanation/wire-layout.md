# Why the wire layout matters

A replay worker may need an event's ID and no other fields. If every
record in a section has the same stride, the reader can find a field
from the record's index and the field's offset. It can verify the frame,
read that field and forward the original bytes as they are.

The same layout helps the verifier read similar data in groups. Fixed
strides, sorted string slabs and 96-byte verification blocks give the
implementation opportunities to check several values together.
Periwinkle uses vector kernels on supported CPUs, including AVX-512,
AVX2 and ARM64 NEON paths where available. Short inputs and unsupported
CPUs can use Go paths. The `safe` build uses Go code for these checks.
A checked frame can then back typed [borrowed views](borrowed-views.md).

A fixed stride can leave bytes unused. For instance, the
[benchmark sensor reading](../../tests/bench/schema/messages.pwk) has
29 bytes of fields and a 32-byte record stride. The default frame
includes a 48-byte header and a 16-byte directory entry before that
record. A compact root saves the entry. A short header saves another
24 bytes and leaves the compatibility ID as the frame's schema
identifier. See the [PWK1 header](../reference/pwk1.md#header) and the
[compact reading measurements](../../tests/bench/README.md#compact-sensor-readings).

## Batch layout

Batching spreads the cost of the header over many records. It also
changes when the reader can get an individual record. A sender may wait
for more readings, and a receiver verifies the batch before taking a
view. For an application that reads a little of every record, a slice
of records keeps each reading together. If the application usually
scans a single field, put that field in a slice so successive values
are next to one another. Each nonempty column adds a directory entry.
Run a small workload with your batch sizes to see when the change pays off.

A shared string slab saves bytes when many records repeat the same
value. A batch with many distinct short strings pays for references and
offsets with less reuse. The [name reuse measurements](../../tests/bench/README.md#how-name-reuse-affects-wire-size)
show where this matters for two particular event fields. The same
repetition can help [Zstandard compression](../reference/compression.md),
especially when similar records are shuffled into columns first.

See [Batch small readings](../how-to/batch-readings.md) for the two layouts
and their size arithmetic.
