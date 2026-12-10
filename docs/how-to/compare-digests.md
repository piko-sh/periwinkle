# Compare logical digests

Use a logical digest when you need to compare the fields a reader sees across frames or formats. Begin with the event from the first tutorial.

## Enable digests

For the [getting started example](../tutorials/01-read-an-event.md#generate-the-package), run this
command from the example project.

```bash
periwinkle generate --out event --emit-tests --emit-digest event.pwk
```

The schema name `replay` gives the files `replay_digest_pwk.go` and
`replay_digest_pwk_test.go`. Omit `--emit-tests` to skip test generation.
In Go, pass `periwinkle.WithEmitDigest(true)` to `Generate` or `GenerateLineage`.

## Compare a value and a frame

Add the following code after encoding `message` in the
[example program](../tutorials/01-read-an-event.md#write-and-read-an-event).

```go
sum, err := message.Digest()
if err != nil {
	log.Fatal(err)
}
frameSum, err := event.DigestEventFrame(frame, nil, nil)
if err != nil {
	log.Fatal(err)
}
fmt.Println(event.EventDigestAlgorithm, sum == frameSum)
```

The example prints `pwkd1-sha256 true`. The frame function verifies the frame
before hashing it. A failed verification or digest returns a zero digest and
an error.

See the [generated digest entry points](../reference/pwkd1.md#generated-entry-points) for lineage and view options.

## Choose a domain

The default domain is empty. Two root types with the same field IDs and
values can then have the same digest. Give each application or message type
a distinct domain when those values must stay separate.

Import `"piko.sh/periwinkle/wire/digest"` and replace the comparison
fragment above with this one. Use the same domain for the value and its
frame. It prints `true`.

```go
domain := []byte("billing.event")
d := digest.NewDigester()
d.Begin(domain)
message.DigestTo(d)
sum, err := d.Sum()
if err != nil {
	log.Fatal(err)
}
opts := digest.FrameOptions{Domain: domain}
frameSum, err := event.DigestEventFrame(frame, nil, &opts)
if err != nil {
	log.Fatal(err)
}
fmt.Println(sum == frameSum)
```

You can also call `view.DigestTo(d)` on a verified view. Call `Begin` before
each value and `Sum` afterward. Reuse the digester to retain scratch space.
Larger inputs can require more storage. Give each concurrent caller its own
digester.

See [what a digest identifies](../explanation/logical-digests.md) and the [PWKD1 reference](../reference/pwkd1.md).
