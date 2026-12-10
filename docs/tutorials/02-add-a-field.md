# Add a field and read an older frame

Use the project and `event.pwkbin` from [Write and read an event](01-read-an-event.md).
You will add a region to the event and see what the new reader returns for a
frame written before that field existed.

## Check the change before generating

From the practice project, run `cp event.pwk event-v1.pwk`. Add this line
after `Payload` in the `Event` record in `event.pwk`.

```pwk
Region string @since(1)
```

`@since(1)` starts a new layout epoch. The new reader can keep using the old
fields at their original locations and supply an empty string when the
frame ends before the new field.

```sh
periwinkle fmt -w event.pwk
periwinkle compatibility event-v1.pwk event.pwk
periwinkle generate --out event --emit-tests event.pwk
go test ./event
```

The compatibility check exits successfully and the generated tests pass.
Keep the old frame on disk for the next step.

## Read both frames

Replace `main.go` with the following program. It opens the original frame
before encoding a new event that includes the added field.

```go
package main

import (
	"fmt"
	"log"
	"os"

	"example.com/replay/event"
)

func main() {
	old, err := os.ReadFile("event.pwkbin")
	if err != nil {
		log.Fatal(err)
	}
	previous, err := event.OpenEvent(old, nil)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Printf("old %d %q\n", previous.ID(), previous.Region())

	message := event.Event{ID: 43, Title: "started", Region: "Jersey"}
	frame, err := event.EncodeEvent(nil, &message)
	if err != nil {
		log.Fatal(err)
	}
	current, err := event.OpenEvent(frame, nil)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Printf("new %d %q\n", current.ID(), current.Region())
}
```

Run `go run .`. The old event still has ID 42, and its missing region reads as
the empty string.

```text
old 42 ""
new 43 "Jersey"
```

See [Change a published schema](../how-to/change-a-schema.md) when you need to
make a change in an existing project.
