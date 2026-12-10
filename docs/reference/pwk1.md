# PWK1 wire layout

Use this page to interpret frame bytes and the output of
[`periwinkle inspect`](cli.md#inspect). Offsets start at zero. The Go
implementation reads and writes multibyte framing integers in little-endian
order. A frame contains a header, a directory when present, and section data.
Its declared length includes padding and must match the bytes supplied to a
frame opener. The v1 wire ceiling is 2 GiB minus 8 bytes, subject to lower
[reader limits](resource-limits.md#frame-verification).

## Header

The first 24 bytes are the same size and shape in both headers.

| Byte offset | Width | Value |
| ---: | ---: | --- |
| 0 | 4 | ASCII magic `PWK1` |
| 4 | 2 | Format version. PWK1 uses `1`. |
| 6 | 2 | Header flags |
| 8 | 4 | Total byte length of the frame |
| 12 | 2 | Count of explicit directory entries |
| 14 | 2 | Root section ID |
| 16 | 8 | Schema compatibility ID |
| 24 | 4 | CRC32C, or zero if the checksum flag is clear. Full header only. |
| 28 | 4 | Reserved. Must be zero. Full header only. |
| 32 | 16 | Exact schema fingerprint bytes. Full header only. |

### Header flags

| Flag | Value | Effect |
| --- | ---: | --- |
| Checksum | `0x0001` | Stores a Castagnoli CRC32C over the frame with bytes 24 to 27 omitted from the calculation. |
| Compact root | `0x0002` | Stores an implicit single-record root immediately after the header. |
| Short header | `0x0004` | Ends the header after the compatibility ID. |

`wire.ParseHeader` checks the header fields, including magic, version, flags
and reserved bytes. `wire.OpenHeader` also checks the frame length, directory
bounds, and the header rules for the selected verification policy. Unknown flag
bits, a compact root with explicit directory entries, or a short header with
a checksum give `wire.ErrUnsupportedFlags`. Checksum validation, when enabled,
uses `wire.VerifyChecksum` or a checksum-checking opener.

See the [header code](../../wire/header.go),
[header tests](../../wire/header_test.go) and [Rocq framing model](../../rocq/proofs/spec/WireFrame.v).

### Short headers

The short header takes 24 bytes. It omits the checksum field, reserved
bytes and fingerprint. It works with a directory or a compact root. Both
ends must understand the flag. A reader configured with
`wire.WithRequireFingerprint()` rejects it with `wire.ErrSchemaMismatch`.
The decoded Go header holds zero values for the missing fingerprint and
checksum.

## Section directory

The directory starts at byte 48 or 24, depending on the header. Each
descriptor takes 16 bytes. These offsets are relative to the start of
one descriptor.

| Byte offset | Width | Value |
| ---: | ---: | --- |
| 0 | 1 | Section kind |
| 1 | 1 | Section flags |
| 2 | 2 | Section ID |
| 4 | 4 | Section data offset from the start of the frame |
| 8 | 4 | Record, vector element or slab entry count |
| 12 | 4 | Record or element stride for a table or vector. Byte length for a slab. |

### Section kinds

| Kind | Name | Layout |
| ---: | --- | --- |
| 1 | Record table | Fixed-width records. The stride follows the schema and is a multiple of eight. |
| 2 | String slab | Offset table followed by sorted, deduplicated UTF-8 bytes. Reserved ID 0. |
| 3 | Blob slab | Offset table followed by sequential blob payloads. Reserved ID 1. |
| 4 | Fixed vector | Fixed-width elements, such as scalars, inline structs, union slots, or references. The stride follows the element layout. |

Schema section IDs range from 2 to 65,534. An explicit descriptor with ID
65,535 is invalid. The low section flag `0x01` selects two-byte offsets
in a string or blob slab. With the flag clear, those offsets take four
bytes. Slabs have a starting offset and one terminal offset per entry.
Offsets are relative to the slab's payload and the final offset gives
its byte length. Each section starts at the first eight-byte boundary
after the previous section or directory. Inter-section and tail padding
must be zero in both verification modes.

Directory verification checks ascending IDs, section placement and bounds,
flags, stride and count budgets, padding, and any applicable schema section
rules. It computes table and vector lengths from count and stride with
wider arithmetic. A generated full verifier also checks slab data, record
fields and references. See [entry points](frame-apis.md#entry-points) for
which checks a Go call performs.

See the [directory verifier](../../wire/directory.go),
[slab reader](../../wire/slab.go), [directory tests](../../wire/directory_test.go) and
[Rocq descriptor model](../../rocq/proofs/spec/DescriptorTables.v).

## Compact roots

A compact root has a zero directory count. It starts at the end of the
header, and the reader exposes an implicit record-table descriptor with
one record. The stride is the length of those record bytes. It must be
nonzero and a multiple of eight. The root ID must be between 2 and 65,534. Generated
encoders offer this layout for a fixed root that needs no other sections.
A root that can use other sections keeps its directory even when those
sections happen to be empty.

Use `wire.WithStrictCompactRoot()` to require the compact layout in strict
mode. Combine it with `wire.WithStrictShortHeader()` to require both flags.
For a full header with CRC32C, choose a matching strict checksum policy.

## Annotated short and compact frame

The [short compact fixture](../../wire/compact_root_test.go#L266) in
`TestShortHeaderCompactRootReaders` has a 16-byte record and occupies
40 bytes. This fixture exercises the wire header and implicit descriptor.

| Byte range | Bytes or value |
| --- | --- |
| 0 to 3 | `50 57 4b 31`, ASCII `PWK1` |
| 4 to 5 | `01 00`, version 1 |
| 6 to 7 | `06 00`, short and compact flags |
| 8 to 11 | `28 00 00 00`, length 40 |
| 12 to 13 | `00 00`, zero explicit sections |
| 14 to 15 | `05 00`, root ID 5 |
| 16 to 23 | `08 07 06 05 04 03 02 01`, compatibility ID |
| 24 to 39 | `01` through `10` in hexadecimal, the 16 record bytes |

In the test, `OpenSection` and `OpenDirectory` expose the same record
starting at byte 24. A reader that selects just one of the two strict
layout options rejects this frame. See [batch or compact readings](../how-to/batch-readings.md)
for an example generated from a schema.
