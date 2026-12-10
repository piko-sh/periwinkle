// Copyright 2026 PolitePixels Limited
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// This project stands against fascism, authoritarianism, and all forms of
// oppression. We built this to empower people, not to enable those who would
// strip others of their rights and dignity.

package codegen

import (
	"bytes"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"piko.sh/periwinkle/internal/compatibility"
	pwkparser "piko.sh/periwinkle/internal/parser"
	"piko.sh/periwinkle/internal/schema"
)

const (
	lineageOptimisationTestSource = `// Copyright 2026 PolitePixels Limited
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// This project stands against fascism, authoritarianism, and all forms of
// oppression. We built this to empower people, not to enable those who would
// strip others of their rights and dignity.

package chargeorder_pwk

import (
	"bytes"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestLineageEncodeWithOptionsAndAppendInspectJSON(t *testing.T) {
	order := ChargeOrder{
		OrderID:    "ord-2026-001",
		CustomerID: 42,
		Total:      Money{MinorUnits: 4999, Currency: CurrencyV2GBP},
		Payment:    PaymentV2Bank{Value: "GB29NWBK60161331926819"},
		Items: []LineItem{
			{SKU: "SKU-001", Quantity: 2, UnitPrice: Money{MinorUnits: 2499, Currency: CurrencyV2GBP}},
		},
		Labels: map[string]string{"env": "prod"},
	}

	wireBytes, err := EncodeChargeOrderWithOptions(nil, &order, wire.EncodeOptions{Checksum: true})
	if err != nil {
		t.Fatalf("EncodeChargeOrderWithOptions failed: %v", err)
	}
	variadicBytes, err := EncodeChargeOrder(nil, &order, wire.WithChecksum(true))
	if err != nil {
		t.Fatalf("EncodeChargeOrder failed: %v", err)
	}
	if !bytes.Equal(wireBytes, variadicBytes) {
		t.Fatalf("EncodeChargeOrderWithOptions diverged from EncodeChargeOrder")
	}

	limits := wire.DefaultVerifyLimits()
	wantJSON, err := InspectChargeOrderJSON(wireBytes, &limits)
	if err != nil {
		t.Fatalf("InspectChargeOrderJSON failed: %v", err)
	}
	gotJSON, err := AppendInspectChargeOrderJSON(nil, wireBytes, &limits, 0)
	if err != nil {
		t.Fatalf("AppendInspectChargeOrderJSON failed: %v", err)
	}
	if !bytes.Equal(gotJSON, wantJSON) {
		t.Fatalf("AppendInspectChargeOrderJSON mismatch:\ngot:  %s\nwant: %s", gotJSON, wantJSON)
	}

	destination := make([]byte, 0, len(wantJSON)+64)
	allocs := testing.AllocsPerRun(20, func() {
		var jsonErr error
		destination, jsonErr = AppendInspectChargeOrderJSON(destination[:0], wireBytes, &limits, 0)
		if jsonErr != nil {
			t.Fatal(jsonErr)
		}
	})
	if allocs != 0 {
		t.Fatalf("warm AppendInspectChargeOrderJSON allocs = %v, want 0", allocs)
	}
}
`
)

const (
	chargeOrderConsumerTestSource = `package chargeorder_pwk

import (
	"encoding/binary"
	"encoding/json"
	"errors"
	"math"
	"strings"
	"testing"

	"piko.sh/periwinkle/wire"
)

type testUpcaster struct {
	failV1V2 error
	failV2V3 error
	hops     int
}

func (u *testUpcaster) UpcastV1ToV2(previous ChargeOrderV1) (ChargeOrderV2, error) {
	u.hops++
	if u.failV1V2 != nil {
		return ChargeOrderV2{}, u.failV1V2
	}
	currency := CurrencyV2(previous.Currency)
	items := make([]LineItemV2, len(previous.Items))
	for index, item := range previous.Items {
		items[index] = LineItemV2{
			SKU:       item.SKU,
			Quantity:  item.Quantity,
			UnitPrice: MoneyV2{MinorUnits: int64(item.AmountCents), Currency: currency},
		}
	}
	return ChargeOrderV2{
		OrderID:    previous.OrderID,
		CustomerID: previous.CustomerID,
		Total:      MoneyV2{MinorUnits: int64(previous.AmountCents), Currency: currency},
		Payment:    upcastPaymentV1ToV2(previous.Payment),
		Items:      items,
		Labels:     previous.Labels,
	}, nil
}

func upcastPaymentV1ToV2(previous PaymentV1) PaymentV2 {
	switch variant := previous.(type) {
	case PaymentV1Cash:
		return PaymentV2Cash{}
	case PaymentV1Voucher:
		return PaymentV2Voucher{Value: variant.Value}
	case PaymentV1Bank:
		return PaymentV2Bank{Value: variant.Value}
	case PaymentV1Token:
		return PaymentV2Token{Value: variant.Value}
	case PaymentV1Card:
		if variant.Value == nil {
			return nil
		}
		return PaymentV2Card{Value: &CardDetailsV2{
			LastFour: variant.Value.LastFour,
			Brand:    variant.Value.Brand,
			Network:  "legacy",
		}}
	default:
		return nil
	}
}

func (u *testUpcaster) UpcastV2ToV3(previous ChargeOrderV2) (ChargeOrderV3, error) {
	u.hops++
	if u.failV2V3 != nil {
		return ChargeOrderV3{}, u.failV2V3
	}
	items := make([]LineItemV3, len(previous.Items))
	for index, item := range previous.Items {
		items[index] = LineItemV3{
			SKU:       item.SKU,
			Quantity:  item.Quantity,
			TaxBps:    2000,
			UnitPrice: MoneyV3{MinorUnits: item.UnitPrice.MinorUnits, Currency: CurrencyV3(item.UnitPrice.Currency)},
		}
	}
	return ChargeOrderV3{
		OrderID:     previous.OrderID,
		CustomerKey: "legacy-customer",
		Total:       MoneyV3{MinorUnits: previous.Total.MinorUnits, Currency: CurrencyV3(previous.Total.Currency)},
		Payment:     upcastPaymentV2ToV3(previous.Payment),
		Items:       items,
		Labels:      previous.Labels,
		Channel:     "upcast",
	}, nil
}

func upcastPaymentV2ToV3(previous PaymentV2) PaymentV3 {
	switch variant := previous.(type) {
	case PaymentV2Cash:
		return PaymentV3Cash{}
	case PaymentV2Voucher:
		return PaymentV3Voucher{Value: variant.Value}
	case PaymentV2Bank:
		return PaymentV3Bank{Value: variant.Value}
	case PaymentV2Token:
		return PaymentV3Token{Value: variant.Value}
	case PaymentV2Card:
		if variant.Value == nil {
			return nil
		}
		return PaymentV3Card{Value: &CardDetailsV3{
			LastFour: variant.Value.LastFour,
			Brand:    variant.Value.Brand,
			Network:  variant.Value.Network,
		}}
	default:
		return nil
	}
}

func sampleOrders(t *testing.T) (v1Bytes, v2Bytes, v3Bytes []byte) {
	t.Helper()
	v1 := ChargeOrderV1{
		OrderID:     "ord-v1-100",
		CustomerID:  9001,
		AmountCents: 1999,
		Currency:    CurrencyV1GBP,
		Payment:     PaymentV1Card{Value: &CardDetailsV1{LastFour: "1234", Brand: "Visa"}},
		Items:       []LineItemV1{{SKU: "A-1", Quantity: 1, AmountCents: 1999}},
		Labels:      map[string]string{"tier": "gold"},
	}
	v2 := ChargeOrderV2{
		OrderID:    "ord-v2-200",
		CustomerID: 9002,
		Total:      MoneyV2{MinorUnits: 2999, Currency: CurrencyV2JPY},
		Payment:    PaymentV2Bank{Value: "GB29NWBK60161331926819"},
		Items:      []LineItemV2{{SKU: "B-2", Quantity: 3, UnitPrice: MoneyV2{MinorUnits: 999, Currency: CurrencyV2JPY}}},
		Labels:     map[string]string{"tier": "silver"},
	}
	v3 := ChargeOrder{
		OrderID:       "ord-v3-300",
		CustomerKey:   "cust-live-300",
		Total:         Money{MinorUnits: 4999, Currency: CurrencyGBP},
		Payment:       PaymentToken{Value: []byte{0x01, 0x02, 0x03}},
		Items:         []LineItem{{SKU: "C-3", Quantity: 2, TaxBps: 2000, UnitPrice: Money{MinorUnits: 2500, Currency: CurrencyGBP}}},
		Labels:        map[string]string{"env": "prod"},
		FixedTag:      [4]uint8{9, 8, 7, 6},
		RiskScore:     math.Inf(1),
		Note:          new("deliver safely <script>"),
		Priority:      new(uint16(3)),
		ReceiptBlob:   []byte("receipt-bytes"),
		Channel:       "api",
		AuditPriority: new(uint32(77)),
	}
	var err error
	v1Bytes, err = EncodeChargeOrderV1(nil, &v1, wire.WithChecksum(true))
	if err != nil {
		t.Fatalf("EncodeChargeOrderV1: %v", err)
	}
	v2Bytes, err = EncodeChargeOrderV2(nil, &v2, wire.WithChecksum(true))
	if err != nil {
		t.Fatalf("EncodeChargeOrderV2: %v", err)
	}
	v3Bytes, err = EncodeChargeOrder(nil, &v3, wire.WithChecksum(true))
	if err != nil {
		t.Fatalf("EncodeChargeOrder: %v", err)
	}
	return v1Bytes, v2Bytes, v3Bytes
}

func TestChargeOrderUpcastChainAndErrors(t *testing.T) {
	v1Bytes, v2Bytes, v3Bytes := sampleOrders(t)
	limits := wire.DefaultVerifyLimits()

	up := &testUpcaster{}
	decodedV1, err := DecodeChargeOrderWithUpcaster(v1Bytes, &limits, up)
	if err != nil {
		t.Fatalf("Decode V1->V3 failed: %v", err)
	}
	if up.hops != 2 || decodedV1.OrderID != "ord-v1-100" || decodedV1.Total.MinorUnits != 1999 {
		t.Fatalf("unexpected V1->V3 result: hops=%d order=%+v", up.hops, decodedV1)
	}

	up.hops = 0
	openedV1, err := OpenChargeOrderWithUpcaster(v1Bytes, &limits, up)
	if err != nil {
		t.Fatalf("Open V1->V3 failed: %v", err)
	}
	if up.hops != 2 || openedV1.OrderID() != "ord-v1-100" || openedV1.Total().MinorUnits() != 1999 {
		t.Fatalf("unexpected Open V1->V3 view: hops=%d id=%q", up.hops, openedV1.OrderID())
	}

	up.hops = 0
	openedV3, err := OpenChargeOrderWithUpcaster(v3Bytes, &limits, up)
	if err != nil {
		t.Fatalf("Open V3 failed: %v", err)
	}
	if up.hops != 0 || openedV3.OrderID() != "ord-v3-300" {
		t.Fatalf("V3 fast path must not call upcaster: hops=%d", up.hops)
	}

	sentinel := errors.New("boom")
	fail1 := &testUpcaster{failV1V2: sentinel}
	_, err = DecodeChargeOrderWithUpcaster(v1Bytes, &limits, fail1)
	if !errors.Is(err, sentinel) || !strings.Contains(err.Error(), "upcast V1 to V2:") {
		t.Fatalf("V1->V2 error wrapping mismatch: %v", err)
	}

	fail2 := &testUpcaster{failV2V3: sentinel}
	_, err = DecodeChargeOrderWithUpcaster(v2Bytes, &limits, fail2)
	if !errors.Is(err, sentinel) || !strings.Contains(err.Error(), "upcast V2 to V3:") {
		t.Fatalf("V2->V3 error wrapping mismatch: %v", err)
	}
}

func TestChargeOrderAdversarialSpoofingAndSalt(t *testing.T) {
	v1Bytes, _, v3Bytes := sampleOrders(t)
	strictLimits := wire.DefaultVerifyLimits()
	compatibleLimits := wire.DefaultVerifyLimits()
	compatibleLimits.Mode = wire.VerifyCompatible

	// A valid checksum isolates the mismatch between the V3 fingerprint and the V1
	// compatibility ID.
	spoofed := append([]byte(nil), v3Bytes...)
	binary.LittleEndian.PutUint64(spoofed[16:24], ExpectedChargeOrderV1SchemaCompatibilityID)
	binary.LittleEndian.PutUint32(spoofed[24:28], wire.ComputeCRC32C(spoofed))

	for _, modeLimits := range []wire.VerifyLimits{strictLimits, compatibleLimits} {
		if _, _, err := DetectChargeOrderRevision(spoofed, &modeLimits); !errors.Is(err, wire.ErrSchemaMismatch) {
			t.Fatalf("DetectChargeOrderRevision(spoofed, mode=%d) = %v, want ErrSchemaMismatch", modeLimits.Mode, err)
		}
		if err := VerifyChargeOrder(spoofed, &modeLimits); !errors.Is(err, wire.ErrSchemaMismatch) {
			t.Fatalf("VerifyChargeOrder(spoofed, mode=%d) = %v, want ErrSchemaMismatch", modeLimits.Mode, err)
		}
		if _, err := OpenChargeOrderWithUpcaster(spoofed, &modeLimits, &testUpcaster{}); !errors.Is(err, wire.ErrSchemaMismatch) {
			t.Fatalf("OpenChargeOrderWithUpcaster(spoofed, mode=%d) = %v, want ErrSchemaMismatch", modeLimits.Mode, err)
		}
	}

	if len(v1Bytes) > wire.HeaderSize {
		nonCanon := append([]byte(nil), v1Bytes...)
		nonCanon = append(nonCanon, 0, 0, 0, 0, 0, 0, 0, 1)
		binary.LittleEndian.PutUint32(nonCanon[8:12], uint32(len(nonCanon)))
		binary.LittleEndian.PutUint32(nonCanon[24:28], wire.ComputeCRC32C(nonCanon))
		if err := VerifyChargeOrder(nonCanon, &strictLimits); !errors.Is(err, wire.ErrNonCanonical) {
			t.Fatalf("VerifyChargeOrder(nonCanon) = %v, want ErrNonCanonical", err)
		}
	}

	unknown := append([]byte(nil), v3Bytes...)
	unknown[32] ^= 0xff
	binary.LittleEndian.PutUint64(unknown[16:24], 0xdeadbeefcafebabe)
	binary.LittleEndian.PutUint32(unknown[24:28], wire.ComputeCRC32C(unknown))
	if err := VerifyChargeOrder(unknown, &compatibleLimits); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("VerifyChargeOrder(unknown) = %v, want ErrSchemaMismatch", err)
	}

	salt := []byte("tenant-salt-v1")
	v1Seed := ChargeOrderV1{OrderID: "salted-1", Currency: CurrencyV1EUR, Payment: PaymentV1Cash{}}
	saltedV1, err := EncodeChargeOrderV1(nil, &v1Seed, wire.WithFingerprintSalt(salt))
	if err != nil {
		t.Fatalf("EncodeChargeOrderV1(salt): %v", err)
	}
	if err := VerifyChargeOrder(saltedV1, &strictLimits); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("unsalted VerifyChargeOrder on salted bytes = %v, want ErrSchemaMismatch", err)
	}
	rev, _, err := DetectChargeOrderRevision(saltedV1, &strictLimits, salt)
	if err != nil || rev != ChargeOrderRevisionV1 {
		t.Fatalf("salted Detect = (%v, %v), want V1", rev, err)
	}
	saltedView, err := OpenChargeOrderWithUpcaster(saltedV1, &strictLimits, &testUpcaster{}, salt)
	if err != nil || saltedView.OrderID() != "salted-1" {
		t.Fatalf("salted OpenChargeOrderWithUpcaster failed: err=%v", err)
	}
}

func TestChargeOrderJSONInspection(t *testing.T) {
	v1Bytes, v2Bytes, v3Bytes := sampleOrders(t)
	limits := wire.DefaultVerifyLimits()

	for _, tc := range []struct {
		wantRev string
		buffer     []byte
	}{
		{wantRev: "V1", buffer: v1Bytes},
		{wantRev: "V2", buffer: v2Bytes},
		{wantRev: "V3", buffer: v3Bytes},
	} {
		out, err := InspectChargeOrderJSON(tc.buffer, &limits)
		if err != nil {
			t.Fatalf("InspectChargeOrderJSON(%s): %v", tc.wantRev, err)
		}
		if !json.Valid(out) {
			t.Fatalf("invalid JSON for %s: %s", tc.wantRev, string(out))
		}
		var env map[string]any
		if err := json.Unmarshal(out, &env); err != nil {
			t.Fatalf("json.Unmarshal(%s): %v", tc.wantRev, err)
		}
		if env["revision"] != tc.wantRev {
			t.Fatalf("revision = %v, want %s", env["revision"], tc.wantRev)
		}
		if !strings.HasPrefix(env["schemaCompatibilityID"].(string), "0x") {
			t.Fatalf("schemaCompatibilityID = %v", env["schemaCompatibilityID"])
		}
		if tc.wantRev == "V3" {
			payload := env["payload"].(map[string]any)
			if payload["RiskScore"] != "Infinity" {
				t.Fatalf("RiskScore = %v, want Infinity", payload["RiskScore"])
			}
			if strings.Contains(string(out), "<script>") {
				t.Fatalf("HTML characters must be escaped in JSON: %s", string(out))
			}
		}
	}
}

func TestChargeOrderZeroAllocationGates(t *testing.T) {
	v1Bytes, v2Bytes, v3Bytes := sampleOrders(t)
	limits := wire.DefaultVerifyLimits()
	up := &testUpcaster{}

	assertZero := func(name string, function func()) {
		t.Helper()
		allocs := testing.AllocsPerRun(50, function)
		if allocs != 0 {
			t.Fatalf("%s allocated %.2f times per run, want 0", name, allocs)
		}
	}

	assertZero("DetectChargeOrderRevision(V3)", func() {
		rev, _, err := DetectChargeOrderRevision(v3Bytes, &limits)
		if err != nil || rev != ChargeOrderRevisionV3 {
			t.Fatalf("unexpected: %v %v", rev, err)
		}
	})
	assertZero("VerifyChargeOrder(V1)", func() {
		if err := VerifyChargeOrder(v1Bytes, &limits); err != nil {
			t.Fatal(err)
		}
	})
	assertZero("VerifyChargeOrder(V2)", func() {
		if err := VerifyChargeOrder(v2Bytes, &limits); err != nil {
			t.Fatal(err)
		}
	})
	assertZero("VerifyChargeOrder(V3)", func() {
		if err := VerifyChargeOrder(v3Bytes, &limits); err != nil {
			t.Fatal(err)
		}
	})
	assertZero("OpenChargeOrderLatest(V3)", func() {
		view, err := OpenChargeOrderLatest(v3Bytes, &limits)
		if err != nil || view.Total().MinorUnits() != 4999 {
			t.Fatalf("unexpected: %v", err)
		}
	})
	assertZero("OpenChargeOrderWithUpcaster(V3)", func() {
		view, err := OpenChargeOrderWithUpcaster(v3Bytes, &limits, up)
		if err != nil || view.Total().MinorUnits() != 4999 {
			t.Fatalf("unexpected: %v", err)
		}
	})
	var matched int
	matcher := ChargeOrderMatcher{
		OnV1: func(view ChargeOrderV1View) error {
			matched += int(view.AmountCents())
			return nil
		},
		OnV2: func(view ChargeOrderV2View) error {
			matched += int(view.Total().MinorUnits())
			return nil
		},
		OnV3: func(view ChargeOrderV3View) error {
			matched += int(view.Total().MinorUnits())
			return nil
		},
	}
	assertZero("MatchChargeOrder(V1)", func() {
		if err := MatchChargeOrder(v1Bytes, &limits, matcher); err != nil {
			t.Fatal(err)
		}
	})
	assertZero("MatchChargeOrder(V3)", func() {
		if err := MatchChargeOrder(v3Bytes, &limits, matcher); err != nil {
			t.Fatal(err)
		}
	})
	if matched == 0 {
		t.Fatal("matcher callbacks did not run")
	}
}
`
	dagBombConsumerTestSource = `package daglin_pwk

import (
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestDAGDiamondJSONAmplificationBombRejected(t *testing.T) {
	// Sharing both edges at each level expands 17 stored nodes into 65,536 JSON
	// paths.
	cur := &Node{Label: "leaf-payload-0123456789abcdef", Weight: 1}
	for range 16 {
		cur = &Node{
			Label:  "diamond-layer-0123456789abcdef",
			Weight: 2,
			Left:   cur,
			Right:  cur,
		}
	}
	root := Graph{ID: 1, Domain: "security", Head: cur}
	encoded, err := EncodeGraph(nil, &root)
	if err != nil {
		t.Fatalf("EncodeGraph: %v", err)
	}

	limits := wire.DefaultVerifyLimits()
	if _, err := InspectGraphJSONWithLimit(encoded, &limits, 4096); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("InspectGraphJSONWithLimit(4096) = %v, want ErrLimitExceeded", err)
	}

	shallowLimits := wire.DefaultVerifyLimits()
	shallowLimits.MaxDepth = 8
	if _, err := InspectGraphJSONWithLimit(encoded, &shallowLimits, 1<<20); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("InspectGraphJSONWithLimit(MaxDepth=8) = %v, want ErrLimitExceeded", err)
	}
}
`
	chargeOrderBenchTestSource = `package chargeorder_pwk

import (
	"encoding/json"
	"testing"

	"piko.sh/periwinkle/wire"
)

type benchUpcaster struct{}

func (benchUpcaster) UpcastV1ToV2(previous ChargeOrderV1) (ChargeOrderV2, error) {
	currency := CurrencyV2(previous.Currency)
	items := make([]LineItemV2, len(previous.Items))
	for index, item := range previous.Items {
		items[index] = LineItemV2{
			SKU:       item.SKU,
			Quantity:  item.Quantity,
			UnitPrice: MoneyV2{MinorUnits: int64(item.AmountCents), Currency: currency},
		}
	}
	return ChargeOrderV2{
		OrderID:    previous.OrderID,
		CustomerID: previous.CustomerID,
		Total:      MoneyV2{MinorUnits: int64(previous.AmountCents), Currency: currency},
		Payment:    PaymentV2Bank{Value: "GB29NWBK60161331926819"},
		Items:      items,
		Labels:     previous.Labels,
	}, nil
}

type jsonOrderFixture struct {
	OrderID    string            ` + "`json:\"order_id\"`" + `
	Payment    string            ` + "`json:\"payment\"`" + `
	Labels     map[string]string ` + "`json:\"labels\"`" + `
	Items      []jsonLineItem    ` + "`json:\"items\"`" + `
	CustomerID uint64            ` + "`json:\"customer_id\"`" + `
	MinorUnits int64             ` + "`json:\"minor_units\"`" + `
	Currency   uint8             ` + "`json:\"currency\"`" + `
}

type jsonLineItem struct {
	SKU        string ` + "`json:\"sku\"`" + `
	MinorUnits int64  ` + "`json:\"minor_units\"`" + `
	Quantity   uint32 ` + "`json:\"quantity\"`" + `
	Currency   uint8  ` + "`json:\"currency\"`" + `
}

func benchFixtures(b *testing.B) (v1Buffer, v2Buffer, jsonBuffer []byte) {
	b.Helper()
	v1 := ChargeOrderV1{
		OrderID:     "ord-bench-10001",
		CustomerID:  99887766,
		AmountCents: 14999,
		Currency:    CurrencyV1GBP,
		Payment:     PaymentV1Bank{Value: "GB29NWBK60161331926819"},
		Items: []LineItemV1{
			{SKU: "SKU-001", Quantity: 2, AmountCents: 4999},
			{SKU: "SKU-002", Quantity: 1, AmountCents: 5001},
		},
		Labels: map[string]string{"env": "prod", "region": "uk"},
	}
	v2 := ChargeOrderV2{
		OrderID:    "ord-bench-10001",
		CustomerID: 99887766,
		Total:      MoneyV2{MinorUnits: 14999, Currency: CurrencyV2GBP},
		Payment:    PaymentV2Bank{Value: "GB29NWBK60161331926819"},
		Items: []LineItemV2{
			{SKU: "SKU-001", Quantity: 2, UnitPrice: MoneyV2{MinorUnits: 4999, Currency: CurrencyV2GBP}},
			{SKU: "SKU-002", Quantity: 1, UnitPrice: MoneyV2{MinorUnits: 5001, Currency: CurrencyV2GBP}},
		},
		Labels: map[string]string{"env": "prod", "region": "uk"},
	}
	jOrder := jsonOrderFixture{
		OrderID:    "ord-bench-10001",
		CustomerID: 99887766,
		MinorUnits: 14999,
		Currency:   0,
		Payment:    "GB29NWBK60161331926819",
		Items: []jsonLineItem{
			{SKU: "SKU-001", Quantity: 2, MinorUnits: 4999, Currency: 0},
			{SKU: "SKU-002", Quantity: 1, MinorUnits: 5001, Currency: 0},
		},
		Labels: map[string]string{"env": "prod", "region": "uk"},
	}
	var err error
	v1Buffer, err = EncodeChargeOrderV1(nil, &v1)
	if err != nil {
		b.Fatal(err)
	}
	v2Buffer, err = EncodeChargeOrder(nil, &v2)
	if err != nil {
		b.Fatal(err)
	}
	jsonBuffer, err = json.Marshal(jOrder)
	if err != nil {
		b.Fatal(err)
	}
	return v1Buffer, v2Buffer, jsonBuffer
}

var (
	benchSinkInt64 int64
	benchSinkBytes []byte
)

func BenchmarkPWK1LatestOpenWithUpcaster(b *testing.B) {
	_, v2Buffer, _ := benchFixtures(b)
	limits := wire.DefaultVerifyLimits()
	up := benchUpcaster{}
	b.SetBytes(int64(len(v2Buffer)))
	for b.Loop() {
		view, err := OpenChargeOrderWithUpcaster(v2Buffer, &limits, up)
		if err != nil {
			b.Fatal(err)
		}
		benchSinkInt64 = view.Total().MinorUnits()
	}
}

func BenchmarkPWK1LatestDecodeWithUpcaster(b *testing.B) {
	_, v2Buffer, _ := benchFixtures(b)
	limits := wire.DefaultVerifyLimits()
	up := benchUpcaster{}
	b.SetBytes(int64(len(v2Buffer)))
	for b.Loop() {
		order, err := DecodeChargeOrderWithUpcaster(v2Buffer, &limits, up)
		if err != nil {
			b.Fatal(err)
		}
		benchSinkInt64 = order.Total.MinorUnits
	}
}

func BenchmarkPWK1V1ToV2UpcastDecode(b *testing.B) {
	v1Buffer, _, _ := benchFixtures(b)
	limits := wire.DefaultVerifyLimits()
	up := benchUpcaster{}
	b.SetBytes(int64(len(v1Buffer)))
	for b.Loop() {
		order, err := DecodeChargeOrderWithUpcaster(v1Buffer, &limits, up)
		if err != nil {
			b.Fatal(err)
		}
		benchSinkInt64 = order.Total.MinorUnits
	}
}

func BenchmarkPWK1V1ToV2UpcastOpen(b *testing.B) {
	v1Buffer, _, _ := benchFixtures(b)
	limits := wire.DefaultVerifyLimits()
	up := benchUpcaster{}
	b.SetBytes(int64(len(v1Buffer)))
	for b.Loop() {
		view, err := OpenChargeOrderWithUpcaster(v1Buffer, &limits, up)
		if err != nil {
			b.Fatal(err)
		}
		benchSinkInt64 = view.Total().MinorUnits()
	}
}

func BenchmarkJSONUnmarshal(b *testing.B) {
	_, _, jsonBuffer := benchFixtures(b)
	b.SetBytes(int64(len(jsonBuffer)))
	for b.Loop() {
		var out jsonOrderFixture
		if err := json.Unmarshal(jsonBuffer, &out); err != nil {
			b.Fatal(err)
		}
		benchSinkInt64 = out.MinorUnits
	}
}

func BenchmarkPWK1InspectJSON(b *testing.B) {
	_, v2Buffer, _ := benchFixtures(b)
	limits := wire.DefaultVerifyLimits()
	b.SetBytes(int64(len(v2Buffer)))
	for b.Loop() {
		out, err := InspectChargeOrderJSON(v2Buffer, &limits)
		if err != nil {
			b.Fatal(err)
		}
		benchSinkBytes = out
	}
}
`
)

func loadChargeOrderLineage(t *testing.T) []schema.LineageRevision {
	t.Helper()
	base := filepath.Join(repositoryRoot(t), "internal", "codegen", "testdata", "lineages", "charge_order")
	versions := []struct {
		name    string
		version uint32
	}{
		{name: "v1.pwk", version: 1},
		{name: "v2.pwk", version: 2},
		{name: "v3.pwk", version: 3},
	}
	revisions := make([]schema.LineageRevision, 0, len(versions))
	for _, entry := range versions {
		raw, err := os.ReadFile(filepath.Join(base, entry.name))
		require.NoError(t, err)
		parsed, parseDiagnostics := pwkparser.Parse(entry.name, raw)
		require.Empty(t, parseDiagnostics, "parse failed for %s: %v", entry.name, parseDiagnostics)
		revisions = append(revisions, schema.LineageRevision{Version: entry.version, Schema: parsed})
	}
	vetDiagnostics := compatibility.VetLineage(revisions, compatibility.WithLineageEmitJSONInspect(true))
	require.Empty(t, vetDiagnostics, "VetLineage failed: %v", vetDiagnostics)
	return revisions
}

func assertNoEncodingJSONImport(t *testing.T, files []GeneratedFile) {
	t.Helper()
	for _, file := range files {
		fileSet := token.NewFileSet()
		parsed, err := parser.ParseFile(fileSet, file.Name, file.Content, parser.ImportsOnly)
		require.NoError(t, err, "go/parser failed on %s", file.Name)
		for _, importSpecification := range parsed.Imports {
			importPath, unquoteErr := strconv.Unquote(importSpecification.Path.Value)
			require.NoError(t, unquoteErr)
			require.NotEqual(t, "encoding/json", importPath, "%s must not import encoding/json", file.Name)
		}
	}
}

func TestGenerateLineageErrors(t *testing.T) {
	t.Parallel()

	v1 := parseAndVetInline(t, `
package order_pwk

schema order

@root
type Order record {
	ID uint32
}
`)
	v2 := parseAndVetInline(t, `
package order_pwk

schema order

@root
type Order record {
	ID string
}
`)
	otherRoot := parseAndVetInline(t, `
package order_pwk

schema order

@root
type Invoice record {
	ID uint32
}
`)

	_, err := generateLineage(nil, Options{})
	require.ErrorIs(t, err, ErrEmptyLineage)

	_, err = generateLineage([]schema.LineageRevision{
		{Version: 1, Schema: v1},
		{Version: 2, Schema: v2},
	}, Options{MaxRevisions: 1})
	require.ErrorIs(t, err, ErrTooManyRevisions)

	_, err = generateLineage([]schema.LineageRevision{{Version: 0, Schema: v1}}, Options{})
	require.ErrorIs(t, err, errInvalidRevision)

	_, err = generateLineage([]schema.LineageRevision{{Version: 1, Schema: nil}}, Options{})
	require.ErrorIs(t, err, errInvalidRevision)

	_, err = generateLineage([]schema.LineageRevision{
		{Version: 1, Schema: v1},
		{Version: 1, Schema: v2},
	}, Options{})
	require.ErrorIs(t, err, errInvalidRevision)

	_, err = generateLineage([]schema.LineageRevision{
		{Version: 1, Schema: v1},
		{Version: 2, Schema: otherRoot},
	}, Options{})
	require.ErrorIs(t, err, errInvalidRevision)

	_, err = generateLineage([]schema.LineageRevision{
		{Version: 1, Schema: &schema.Schema{Name: "empty", Package: "empty"}},
	}, Options{})
	require.ErrorIs(t, err, errMissingRoot)

	noPackage := &schema.Schema{
		Name: "order",
		Records: []schema.RecordDeclaration{
			{Name: "Order", IsRoot: true},
		},
	}
	_, err = generateLineage([]schema.LineageRevision{{Version: 1, Schema: noPackage}}, Options{})
	require.ErrorIs(t, err, ErrInvalidPackage)
}

func TestGenerateLineageSingleRevisionOmitsUpcaster(t *testing.T) {
	t.Parallel()

	revisions := loadChargeOrderLineage(t)[:1]
	files, err := generateLineage(revisions, Options{
		EmitTests:       true,
		EmitJSONInspect: false,
	})
	require.NoError(t, err)
	require.Len(t, files, 3)

	for _, file := range files {
		assertValidGeneratedFile(t, file)
		assert.NotContains(t, string(file.Content), "ChargeOrderUpcaster",
			"1-revision lineage must not emit Upcaster in %s", file.Name)
		assert.NotContains(t, string(file.Content), "InspectChargeOrderJSON",
			"default lineage must not emit JSON inspection in %s", file.Name)
	}
	assertNoEncodingJSONImport(t, files)

	moduleDirectory := createTempConsumerModule(t)
	writeGeneratedPackage(t, moduleDirectory, "chargeorder_pwk", files)
	runGoTest(t, moduleDirectory, "./chargeorder_pwk")
}

func TestGenerateSingleSchemaJSONInspect(t *testing.T) {
	t.Parallel()

	revisions := loadChargeOrderLineage(t)
	v3 := revisions[2].Schema

	defaultFiles, err := generate(v3, Options{EmitTests: false, EmitJSONInspect: false})
	require.NoError(t, err)
	require.Len(t, defaultFiles, 1)

	jsonFiles, err := generate(v3, Options{EmitTests: true, EmitJSONInspect: true})
	require.NoError(t, err)
	require.Len(t, jsonFiles, 3)
	assert.Equal(t, defaultFiles[0].Content, jsonFiles[0].Content)
	for _, file := range jsonFiles {
		assertValidGeneratedFile(t, file)
	}
	assertNoEncodingJSONImport(t, jsonFiles)

	moduleDirectory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, moduleDirectory, "chargeorder_pwk", jsonFiles)
	singleJSONTest := `package chargeorder_pwk

import (
	"encoding/json"
	"errors"
	"math"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestSingleSchemaJSONInspect(t *testing.T) {
	const wantNote = "fragile <box> & \"quote\""
	coupon := Money{MinorUnits: -500, Currency: CurrencyGBP}
	order := ChargeOrder{
		OrderID:     "ord-single-1",
		CustomerKey: "cust-42",
		Total:       Money{MinorUnits: 4299, Currency: CurrencyGBP},
		Payment:     PaymentCard{Value: &CardDetails{LastFour: "4242", Brand: "Visa", Network: "EMV"}},
		Items:       []LineItem{{SKU: "SKU-1", Quantity: 2, TaxBps: 2000, UnitPrice: Money{MinorUnits: 2150, Currency: CurrencyGBP}}},
		Labels:      map[string]string{"env": "prod", "region": "uk"},
		FixedTag:    [4]uint8{1, 2, 3, 4},
		RiskScore:   math.NaN(),
		Note:        new(wantNote),
		Priority:    new(uint16(7)),
		Coupon:      &coupon,
		ReceiptBlob: []byte{0xde, 0xad, 0xbe, 0xef},
		Channel:     "web",
	}
	encoded, err := EncodeChargeOrder(nil, &order)
	if err != nil {
		t.Fatalf("EncodeChargeOrder: %v", err)
	}
	rawJSON, err := InspectChargeOrderJSON(encoded, nil)
	if err != nil {
		t.Fatalf("InspectChargeOrderJSON: %v", err)
	}
	if !json.Valid(rawJSON) {
		t.Fatalf("invalid JSON: %s", string(rawJSON))
	}
	var env map[string]any
	if err := json.Unmarshal(rawJSON, &env); err != nil {
		t.Fatalf("json.Unmarshal: %v", err)
	}
	if env["revision"] != "V1" {
		t.Fatalf("revision = %v, want V1", env["revision"])
	}
	payload := env["payload"].(map[string]any)
	if payload["RiskScore"] != "NaN" {
		t.Fatalf("RiskScore = %v, want NaN", payload["RiskScore"])
	}
	if payload["Note"] != wantNote {
		t.Fatalf("Note = %v, want %q", payload["Note"], wantNote)
	}
	if _, err := InspectChargeOrderJSONWithLimit(encoded, nil, 16); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("small limit err = %v, want ErrLimitExceeded", err)
	}
}
`
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "single_json_test.go"), []byte(singleJSONTest), 0o600))
	runGoTest(t, moduleDirectory, "./chargeorder_pwk")
}

func TestGenerateLineageChargeOrderEndToEnd(t *testing.T) {
	t.Parallel()

	revisions := loadChargeOrderLineage(t)

	defaultFiles, err := generateLineage(revisions, Options{
		EmitTests:       false,
		EmitJSONInspect: false,
	})
	require.NoError(t, err)
	require.Len(t, defaultFiles, 4)
	assertNoEncodingJSONImport(t, defaultFiles)

	files, err := generateLineage(revisions, Options{
		EmitTests:       true,
		EmitJSONInspect: true,
	})
	require.NoError(t, err)
	require.Len(t, files, 6)
	for _, file := range files {
		assertValidGeneratedFile(t, file)
	}
	assertNoEncodingJSONImport(t, files)

	moduleDirectory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, moduleDirectory, "chargeorder_pwk", files)

	require.NoError(t, os.WriteFile(
		filepath.Join(packageDirectory, "lineage_consumer_test.go"),
		[]byte(chargeOrderConsumerTestSource),
		0o600,
	))

	runGoTest(t, moduleDirectory, "-v", "./chargeorder_pwk")

	compilerOutput := runGoCommand(t, moduleDirectory, "build", "-gcflags=-m=2 -d=ssa/check_bce/debug=1", "./chargeorder_pwk")
	assertInlineCosts(t, compilerOutput, []string{
		"EncodeChargeOrder",
		"OpenChargeOrderLatest",
		"VerifyChargeOrderLatest",
		"MoneyV3View.MinorUnits",
		"MoneyV3View.Currency",
		"(*ChargeOrderV1View).AmountCents",
		"(*ChargeOrderV3View).RiskScore",
	})
	assertNoBoundsChecks(t, packageDirectory, "charge_order_v1_pwk.go", compilerOutput, []string{
		"ChargeOrderV1View.AmountCents",
		"MoneyV1View.MinorUnits",
	})
	assertNoBoundsChecks(t, packageDirectory, "charge_order_v3_pwk.go", compilerOutput, []string{
		"MoneyV3View.MinorUnits",
		"MoneyV3View.Currency",
		"ChargeOrderV3View.RiskScore",
	})
	assert.NotContains(t, compilerOutput, "moved to heap: view")
	assert.NotContains(t, compilerOutput, "moved to heap: sections")

	if toolPath, lookupErr := exec.LookPath("fieldalignment"); lookupErr == nil {
		command := exec.CommandContext(t.Context(), toolPath, "-fix", "-diff", "./chargeorder_pwk")
		command.Dir = moduleDirectory
		command.Env = append(os.Environ(), "GOWORK=off")
		output, alignmentErr := command.CombinedOutput()
		require.NoError(t, alignmentErr, "fieldalignment reported diffs on generated lineage:\n%s", string(output))
		assert.Empty(t, strings.TrimSpace(string(output)))
	}
}

func TestGenerateLineageBenchmarkHarness(t *testing.T) {
	t.Parallel()

	revisions := loadChargeOrderLineage(t)[:2]
	files, err := generateLineage(revisions, Options{
		EmitTests:       false,
		EmitJSONInspect: true,
	})
	require.NoError(t, err)

	exportDirectory := os.Getenv("PWK_LINEAGE_BENCH_EXPORT_DIR")
	moduleDirectory := exportDirectory
	if exportDirectory == "" {
		moduleDirectory = t.TempDir()
	}
	writeConsumerModule(t, moduleDirectory, "pwktestconsumer")

	packageDirectory := writeGeneratedPackage(t, moduleDirectory, "chargeorder_pwk", files)
	require.NoError(t, os.WriteFile(
		filepath.Join(packageDirectory, "lineage_bench_test.go"),
		[]byte(chargeOrderBenchTestSource),
		0o600,
	))

	if exportDirectory != "" {
		return
	}
	if testing.Short() {
		runGoCommand(t, moduleDirectory, "test", "-c", "-o", filepath.Join(moduleDirectory, "lineagebench.test"), "./chargeorder_pwk")
		return
	}
	runGoCommand(t, moduleDirectory, "test", "-run=^$", "-bench=.", "-benchtime=1x", "-benchmem", "./chargeorder_pwk")
}

func TestGenerateLineageRetiredPrefixAndDAGBomb(t *testing.T) {
	t.Parallel()

	allRevisions := loadChargeOrderLineage(t)
	retiredFiles, err := generateLineage(allRevisions[1:], Options{
		EmitTests:       true,
		EmitJSONInspect: true,
	})
	require.NoError(t, err)
	for _, file := range retiredFiles {
		assertValidGeneratedFile(t, file)
	}

	dagV1 := parseAndVetInline(t, `
package daglin_pwk

schema dag_lineage

@dag
type Node record {
	Label string
	Left  ?Node
	Right ?Node
}

@root
type Graph record {
	Name string
	Head ?Node
}
`)
	dagV2 := parseAndVetInline(t, `
package daglin_pwk

schema dag_lineage

@dag
type Node record {
	Label  string
	Weight uint32
	Left   ?Node
	Right  ?Node
}

@root
type Graph record {
	ID     uint64
	Domain string
	Head   ?Node
}
`)
	dagRevisions := []schema.LineageRevision{
		{Version: 1, Schema: dagV1},
		{Version: 2, Schema: dagV2},
	}
	dagDiagnostics := compatibility.VetLineage(dagRevisions, compatibility.WithLineageEmitJSONInspect(true))
	require.Empty(t, dagDiagnostics)

	dagFiles, err := generateLineage(dagRevisions, Options{
		EmitTests:       true,
		EmitJSONInspect: true,
	})
	require.NoError(t, err)
	for _, file := range dagFiles {
		assertValidGeneratedFile(t, file)
	}
	assertNoEncodingJSONImport(t, dagFiles)

	moduleDirectory := createTempConsumerModule(t)
	writeGeneratedPackage(t, moduleDirectory, "retired_pwk", retiredFiles)
	dagDirectory := writeGeneratedPackage(t, moduleDirectory, "daglin_pwk", dagFiles)
	require.NoError(t, os.WriteFile(
		filepath.Join(dagDirectory, "dag_bomb_test.go"),
		[]byte(dagBombConsumerTestSource),
		0o600,
	))
	runGoTest(t, moduleDirectory, "./retired_pwk", "./daglin_pwk")
}

func TestGenerateLineageEmitRocqDirectives(t *testing.T) {
	revisions := loadChargeOrderLineage(t)

	defaultFiles, err := generateLineage(revisions, Options{
		EmitTests:       true,
		EmitJSONInspect: true,
	})
	require.NoError(t, err)
	require.NotEmpty(t, defaultFiles)

	for _, file := range defaultFiles {
		assertValidGeneratedFile(t, file)
		require.NotContains(t, string(file.Content), "//rocq:",
			"default lineage generation for %s must emit zero //rocq: comments", file.Name)
	}

	optInFiles, err := generateLineage(revisions, Options{
		EmitTests:          true,
		EmitJSONInspect:    true,
		EmitRocqDirectives: true,
	})
	require.NoError(t, err)
	require.Len(t, optInFiles, len(defaultFiles))

	assertNoEncodingJSONImport(t, optInFiles)

	var combined bytes.Buffer
	for index := range optInFiles {
		assertValidGeneratedFile(t, optInFiles[index])
		require.Equal(t, defaultFiles[index].Name, optInFiles[index].Name)
		require.Equal(t,
			string(formatWithoutComments(t, defaultFiles[index].Name, defaultFiles[index].Content)),
			string(formatWithoutComments(t, optInFiles[index].Name, optInFiles[index].Content)),
			"opt-in EmitRocqDirectives must not alter executable Go AST for lineage file %s", optInFiles[index].Name,
		)
		combined.Write(optInFiles[index].Content)
	}

	allText := combined.String()
	assert.Contains(t, allText, "//rocq:noimport encoding/json,reflect,unsafe scope=direct")
	assert.Contains(t, allText, "//rocq:no-narrowing package")
	assert.Contains(t, allText, "//rocq:ensures upcaster == nil ==> result.1 != nil claim=P-LINEAGE-DISPATCH")
	assert.Contains(t, allText, "wire.GrowFrameOutput(")
	assert.Contains(t, allText, "claim=P-LINEAGE-CANONICAL")
	assert.Contains(t, allText, "//rocq:agrees reference=linux/amd64@default")

	moduleDirectory := createTempConsumerModule(t)
	writeGeneratedPackage(t, moduleDirectory, "charge_order_pwk", optInFiles)

	runGoCommand(t, moduleDirectory, "vet", "./...")
	runGoCommand(t, moduleDirectory, "vet", "-tags", "safe", "./...")
	if fieldAlignmentTool, lookupErr := exec.LookPath("fieldalignment"); lookupErr == nil {
		runGoCommand(t, moduleDirectory, "vet", "-vettool="+fieldAlignmentTool, "./...")
	}
	runGoTest(t, moduleDirectory, "-count=1", "./...")
	runGoTest(t, moduleDirectory, "-tags", "safe", "-count=1", "./...")
}

func TestLineageAppendInspectJSONAndEncodeWithOptions(t *testing.T) {
	t.Parallel()

	revisions := loadChargeOrderLineage(t)[:2]
	files, err := generateLineage(revisions, Options{
		EmitTests:       false,
		EmitJSONInspect: true,
	})
	require.NoError(t, err)

	moduleDirectory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, moduleDirectory, "chargeorder_pwk", files)
	require.NoError(t, os.WriteFile(
		filepath.Join(packageDirectory, "lineage_opt_test.go"),
		[]byte(lineageOptimisationTestSource),
		0o600,
	))

	compilerOutput := runGoCommand(t, moduleDirectory, "build", "-gcflags=-m=2", "./chargeorder_pwk")
	assert.NotContains(t, compilerOutput, "moved to heap: encoder")
	assert.NotContains(t, compilerOutput, "moved to heap: view")
	assert.NotContains(t, compilerOutput, "moved to heap: sections")

	runGoTest(t, moduleDirectory, "-v", "-count=1", "./chargeorder_pwk")
}

func TestGenerateLineageAliasesTheLatestBuilderDecoderAndIdentity(t *testing.T) {
	t.Parallel()

	files, err := generateLineage(loadChargeOrderLineage(t), Options{})
	require.NoError(t, err)
	var lineage string
	for _, file := range files {
		if strings.Contains(file.Name, "lineage") {
			lineage = string(file.Content)
		}
	}
	require.NotEmpty(t, lineage, "the lineage file is generated")
	for _, alias := range []string{
		"ChargeOrderEncoder = ChargeOrderV3Encoder",
		"ChargeOrderBuilder = ChargeOrderV3Builder",
		"ChargeOrderDecoder = ChargeOrderV3Decoder",
		"ChargeOrderIdentity = ChargeOrderV3Identity",
	} {
		assert.Contains(t, lineage, alias, "callers name the latest revision's types without its suffix")
	}
}
