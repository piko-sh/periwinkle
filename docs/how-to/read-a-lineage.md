# Read a lineage and upcast older frames

Keep a lineage when your program must read deployed frames after a
breaking schema change. This example changes an invoice's integer amount to
an inline `Money` value and carries its note forward. Start in a Go module using the same checkout as
your compiler, as in the [event tutorial](../tutorials/01-read-an-event.md).

Save these files under `schemas/invoice/`. They share the same package,
schema and root names.

`v1_init.pwk`

```pwk
package invoice

schema billing

@root
type Invoice record {
    Amount int64
    Note   string
}
```

`v2_money.pwk`

```pwk
package invoice

schema billing

type Money struct {
    MinorUnits int64
}

@root
type Invoice record {
    Total Money
    Note  string
}
```

```sh
periwinkle vet --lineage schemas/invoice
periwinkle compatibility --lineage schemas/invoice
periwinkle generate --lineage --out invoice --emit-tests schemas/invoice
go mod tidy
go test ./invoice
```

Implement the upcaster in the application. For example, in the module
`example.com/replay`, save this as `lineage_test.go` in the module root.

```go
package main

import (
	"testing"

	"example.com/replay/invoice"
)

type invoiceUpcaster struct{}

func (invoiceUpcaster) UpcastV1ToV2(previous invoice.InvoiceV1) (invoice.InvoiceV2, error) {
	return invoice.InvoiceV2{
		Total: invoice.MoneyV2{MinorUnits: previous.Amount},
		Note:  previous.Note,
	}, nil
}

func TestReadV1Invoice(t *testing.T) {
	frame, err := invoice.EncodeInvoiceV1(nil, &invoice.InvoiceV1{Amount: 1999, Note: "original"})
	if err != nil {
		t.Fatal(err)
	}
	current, err := invoice.DecodeInvoiceWithUpcaster(frame, nil, invoiceUpcaster{})
	if err != nil {
		t.Fatal(err)
	}
	if current.Total.MinorUnits != 1999 || current.Note != "original" {
		t.Fatalf("unexpected upcast invoice: %+v", current)
	}
}
```

Run `go test . -run '^TestReadV1Invoice$'`. In an existing application,
repeat the test with frames saved before the change. Use
`Match<Root>` if each revision needs its own behaviour, or
`Open<Root>WithUpcaster` if callers need a latest-revision view.

When comparing a deployed lineage with a proposed replacement, pass the
deployed directory first to `periwinkle compatibility --lineage`. The
comparison checks that the replacement keeps every deployed revision.
See [lineage rules and generated entry points](../reference/schema-compatibility.md#lineages).
