# What a digest identifies

A cache that stores finished frames can hash the frame bytes. For
example, use `sha256.Sum256(frame)` after encoding. With a fixed schema
and encode configuration, the canonical bytes capture both the logical
value and how it shares `@dag` and `@shared` records. Adding a checksum
or choosing a different layout changes the bytes. If you key a cache
by exact schema and use short headers, include the schema fingerprint
separately in the key.

Sometimes the caller cares about the fields the reader can see. A
PWKD1 logical digest hashes those fields, along with an application
domain. It identifies fields by stable ID, so a rename can keep the
digest. Adding a field leaves the digest alone while its value matches
the value an older frame would supply for the missing field. An
explicit optional zero still counts as present.

A domain gives the same field IDs and values a different meaning in
two applications or root types. Choose a domain for each kind of
value you need to distinguish, and use those same bytes for frame,
view and Go value hashing. With revisions, the chosen reader or
matched lineage revision determines which fields enter the digest.

See [how to compare a value and a frame](../how-to/compare-digests.md)
and [the PWKD1 reference](../reference/pwkd1.md).
