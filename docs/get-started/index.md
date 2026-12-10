# Get started

Use Periwinkle when your Go program needs to write structured binary data or
read selected fields from it. For example, a replay service can route an event
by reading its ID and leave the payload in the original frame.

The schema describes the records and which ones can start a frame. The
`periwinkle` command reads that schema and generates a Go package. Its encoder
turns a Go value into a *frame*, one complete binary message. Its opener checks
the bytes and returns a typed *view*. A view reads from the frame, so the
bytes stay in place until the caller finishes using the view.

[Install the command](install.md), then
[write and read an event](../tutorials/01-read-an-event.md). See
[Why the wire layout matters](../explanation/wire-layout.md) for the costs and
benefits of keeping the frame in that form.
