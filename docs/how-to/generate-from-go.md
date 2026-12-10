# Generate and publish from Go

Embed the compiler when your application already holds the schema in
memory or needs to decide where the output goes. Use the same parser,
vetter and generator as the CLI.

This function takes a context, the schema filename and contents, and an
open output root. The caller opens the destination with `os.OpenRoot`
and closes it when all uses are finished.

```go
package compiler

import (
	"context"
	"os"

	"piko.sh/periwinkle"
)

func publish(ctx context.Context, filename string, source []byte, root *os.Root) error {
	schema, err := periwinkle.ParseNamedContext(ctx, filename, source)
	if err != nil {
		return err
	}
	files, err := periwinkle.GenerateContext(ctx, schema, periwinkle.WithEmitTests(true))
	if err != nil {
		return err
	}
	return periwinkle.WriteFilesContext(ctx, root, files)
}
```

Call `VetContext` after parsing if you want findings before sending the
schema to the generator. A successful parse can still leave semantic
errors. To inspect a generation error, use
`errors.AsType[*periwinkle.VetError]`. To review the generated source
without publishing it, use the returned files directly.

Check the resulting package with `go test`. Each file is published
atomically, and a batch may be partly written if a later file fails.
See the [compiler GoDoc](../../doc.go) and [output limits](../reference/resource-limits.md#files-and-batches).
