# Install Periwinkle

Use Go 1.27 or later and a [Periwinkle checkout](https://github.com/piko-sh/periwinkle).
Run these commands from the checkout root.

```sh
GOWORK=off go -C cmd/periwinkle install .
periwinkle version
```

Add your Go binary directory to `PATH` if the shell cannot find `periwinkle`.
Go installs it under `GOBIN` when that variable is set, or under the first
`GOPATH` entry's `bin` directory otherwise. `periwinkle version` prints the
compiler, wire format and Go versions.

The [tutorial](../tutorials/01-read-an-event.md) uses a local module replacement
so the compiler and generated runtime come from the same checkout. Keep that
pair together when reproducing the examples.
