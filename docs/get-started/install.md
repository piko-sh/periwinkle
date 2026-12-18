# Install Periwinkle

Use Go 1.27 or later. Install a released compiler with:

```sh
go install piko.sh/periwinkle/cmd/periwinkle@latest
periwinkle version
```

To build the compiler from a [Periwinkle checkout](https://github.com/piko-sh/periwinkle)
instead, run this from the checkout root. The checkout's `go.work` builds it
against the library in the same checkout.

```sh
go -C cmd/periwinkle install .
```

Add your Go binary directory to `PATH` if the shell cannot find `periwinkle`.
Go installs it under `GOBIN` when that variable is set, or under the first
`GOPATH` entry's `bin` directory otherwise. `periwinkle version` prints the
compiler, wire format and Go versions.

The [tutorial](../tutorials/01-read-an-event.md) uses a local module replacement
so the compiler and generated runtime come from the same checkout. Keep that
pair together when reproducing the examples.
