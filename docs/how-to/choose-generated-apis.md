# Choose which APIs to generate

Generate the APIs your application calls. Start with the working
[event project](../tutorials/01-read-an-event.md) and try a separate output
directory so you can inspect the smaller package.

For a reader that opens frames and accesses fields in place, keep views and
verification. This example drops encoding, owned decoding and the partial
and trusted openers. It keeps the ordinary field getters and pinned strings.

```sh
periwinkle generate --out eventreader --emit-encoder=false \
    --emit-decode-mode=none --emit-partial-views=false \
    --accessors=pinned event.pwk
go test ./eventreader
```

Leave `--emit-tests` out of this generation command because generated
tests exercise the encoder and decoder. To keep root decoding and
omit child decoders, choose `--emit-decode-mode=root`.

For an encoder that also checks the frames it writes, use
`--emit-views=false` and keep the default verify-on-encode support. Set
`EncodeOptions.Limits` for the check to run. If an application needs
`Open<Root>Trusted` but no section openers, set `--emit-trusted-view=true`
explicitly with `--emit-partial-views=false`.

See the [generation settings](../reference/generation.md) for option
precedence, defaults and required combinations.
