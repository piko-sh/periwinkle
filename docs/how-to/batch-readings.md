# Batch small readings

Group sensor readings that can wait for the same send. A batch shares
header and directory bytes, at the cost of waiting to fill it and
verifying it as a whole.

## Put readings in one frame

In the sensor schema, declare `Reading` as an ordinary record without
`@root` and put the slice on a new root.

```pwk
@root
type Batch record {
    Readings []Reading
}
```

Generate the schema, then call `EncodeBatch(nil, &Batch{Readings: readings})`. A nonempty batch uses 88
bytes for the header, two 16-byte directory entries and the root, plus 32 bytes per
reading. Limit both the count and the time you wait to fill a batch. The receiver
verifies the whole batch before returning a view.

| Readings | Separate default frames | One batch | One batch from a single sensor |
| ---: | ---: | ---: | ---: |
| 1 | 96 B | 120 B | 128 B |
| 4 | 384 B | 216 B | 176 B |
| 16 | 1,536 B | 600 B | 368 B |
| 256 | 24,576 B | 8,280 B | 4,208 B |

The last column uses the following schema. Use it only when IDs are consecutive
and all readings come from one sensor. Store the first ID and a base timestamp
once. Each sample then costs 16 bytes.

```pwk
type Sample struct {
    Value       float64
    OffsetNanos uint32
    Active      bool
}

@root
type SensorBatch record {
    FirstID   uint64
    BaseNanos uint64
    Sensor    uint32
    Samples   []Sample
}
```

For sample `i`, recover the ID as `FirstID + uint64(i)` and the timestamp as
`BaseNanos + uint64(sample.OffsetNanos)`. Check both additions for overflow.
Start a new batch if the timestamp precedes the base or is more than
4,294,967,295 nanoseconds later. Check the difference before converting to
`uint32` so the offset cannot wrap.

Open the batch with the generated opener and check its reading count
against the number you sent. See [how batch layout changes lookup and size](../explanation/wire-layout.md#batch-layout).

## Use a compact root for a single fixed reading

When readings must travel individually, try a compact root. For a
fixed-size root that needs no other sections, it removes the directory
entry. Add a short header only when both peers support it and your
identity policy can use the compatibility ID alone.

```go
options := wire.EncodeOptions{CompactRoot: true, ShortHeader: true}
frame, err := EncodeReadingWithOptions(nil, &reading, options)
```

In this fragment, the generated reading type and encoder are in scope.
The [benchmark reading](../../tests/bench/schema/messages.pwk) takes 56
bytes with both options and 96 bytes with the default layout. Open the
result with the matching generated reader and check the field values.
See the [PWK1 reference](../reference/pwk1.md#compact-roots) for eligibility
and verification rules.
