# Keep data from borrowed frames

Keep the bytes unchanged while anything reads from them. This includes child
views, iterators, pinned strings, and borrowed byte slices. If your reader
returns a buffer to a pool before its caller is done, detach what you need.

| What you need to keep | What to do before releasing the buffer |
| --- | --- |
| A few fields | Read numbers directly, use copying string getters, and copy any borrowed slices. |
| A view | Call `Open<Root>Clone` while the incoming bytes are still available and unchanged. |
| A Go value to edit | Call `Decode` on the verified view. |
| Only the string table | Call `CloneStringSlab` and keep references from the same frame. |

If you use a reusable decoder in copy mode, the decoded data can outlive the
input frame. Its arrays and copied blobs can still be overwritten by the
next decode or reset. See [decoding and ownership](../reference/frame-apis.md#decoding).

## Memory-mapped frames

Views and directories can borrow a memory-mapped frame. Store frames back to back
and pass each opener the exact byte range of one frame. PWK1 aligns sections to
eight bytes and needs no page padding. If your storage requires page-aligned writes,
align the batch of frames and keep any extra padding outside the frames.

- Keep the mapping in place until no view, child view, iterator, borrowed byte slice
  or pinned string from it is in use. Unmapping earlier makes the next read fault.
- Map the file read-only and keep the mapped bytes unchanged. To replace the frame,
  write a new file, rename it over the old one and map the new file.
- Results from `Decode` and from `DecodeInto` with `wire.CopyStrings` outlive the
  mapping. With `wire.PinStrings`, keep the mapping while using borrowed data.
- Full verification can read pages throughout a frame. When you already trust the
  bytes and need only a few records, see [partial views](../reference/frame-apis.md#partial-views).
