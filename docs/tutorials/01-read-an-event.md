# Write and read an event

You will turn a schema into a Go package, write an event to disk, and read
its ID and title from the saved frame. [Install Periwinkle](../get-started/install.md)
first. Start in the checkout root with the command on your `PATH`.

## Set up the project

Create a practice project beside the checkout.

```sh
mkdir ../replay-example
cd ../replay-example
export GOWORK=off
go mod init example.com/replay
go mod edit -replace \
    piko.sh/periwinkle=../periwinkle
```

If your checkout has a different name, adjust the replacement path. This
project will use the runtime from the same checkout as the compiler.

## Generate the package

Save the following as `event.pwk`. The `@root` record is the entry point for a frame.

```pwk
package event

schema replay

@root
type Event record {
    ID      uint64
    Title   string
    Payload []byte
}
```

```bash
periwinkle fmt -w event.pwk
periwinkle vet event.pwk
periwinkle generate --out event \
    --emit-tests event.pwk
go mod tidy
go test ./event
```

The command writes Go files in `event/`. The tests compile and exercise the
package you just generated.

## Write and read an event

Save this as `main.go` in the practice project.

```go
package main

import (
	"fmt"
	"log"
	"os"

	"example.com/replay/event"
)

func main() {
	message := event.Event{ID: 42, Title: "started", Payload: []byte("details")}
	frame, err := event.EncodeEvent(nil, &message)
	if err != nil {
		log.Fatal(err)
	}
	if err := os.WriteFile("event.pwkbin", frame, 0o600); err != nil {
		log.Fatal(err)
	}

	buffer, err := os.ReadFile("event.pwkbin")
	if err != nil {
		log.Fatal(err)
	}
	view, err := event.OpenEvent(buffer, nil)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(view.ID(), view.Title())
}
```

Run `go run .`. You should see `42 started` and a new `event.pwkbin` file.

The opener verifies the frame before returning the view. The view still reads
from `buffer`, so keep those bytes unchanged while you use it. Leave
`event.pwkbin` in place for the [next lesson](02-add-a-field.md).
