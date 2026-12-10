# Why views borrow frame bytes

Opening a frame joins two operations. The generated opener checks the
bytes against a schema and gives the caller a view that can find fields
without decoding a Go object. A router reading one event ID can then
forward the same frame. A browser or analyser that needs many fields
can keep the view and skip copying the parts it only reads.

The verifier's result describes the bytes as they were checked. When a
caller reuses a pooled buffer or unmaps a file, the view can no longer
rely on those bytes. Keep the frame available and unchanged for every
result that borrows it. Copying a view still refers to the same frame.
A string getter that copies, a full decode, and a cloned frame all give
the caller different ways to retain data.

Partial section views trade some checks for access to a smaller part of
the frame. Checksum verification can still read the full frame. Trusted
root views are narrower and useful when a caller has already verified
those exact bytes for the same root and schema. When a caller already
holds the full verified view, it can read the ID directly from it.

See [what each opener verifies](../reference/frame-apis.md#entry-points)
and [how to retain data from a borrowed frame](../how-to/retain-frame-data.md).
