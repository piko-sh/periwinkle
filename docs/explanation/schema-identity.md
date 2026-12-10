# How readers identify schema revisions

Suppose one version of an event adds a `Region` field. A new reader
still needs to find the old ID at the same offset. An old reader must
be able to use the fields it recognises. The layout epoch introduced
by `@since` tells the new reader which fields can be missing. In that
case, the reader supplies the declared default, zero value or absence.

Two identifiers support different checks. The compatibility ID
identifies a compatible schema family. The fingerprint identifies the
exact canonical schema. Compatible verification can accept another
fingerprint with the same compatibility ID, while strict verification
with a full header checks both. A short header carries only the
compatibility ID. A salt changes the schema identity used by a
generated writer and reader. Use a matching policy at both ends.

A breaking change can move or reinterpret data an old reader expects
to find. A lineage stores separate schemas with distinct identities.
Its generated reader can pick the schema the frame was written with.
An upcaster translates an older Go value using application rules the
compiler cannot infer, such as how to turn a stored amount into a
value with more fields.

A field's [logical digest ID](../reference/pwkd1.md#identity) serves
another purpose. It labels the field in the digest even if the name
changes. The wire layout and the digest both use schema information,
but each has its own identity rules.

See [schema compatibility and lineages](../reference/schema-compatibility.md)
for the exact rules.
