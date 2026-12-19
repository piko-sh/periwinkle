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
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
)

const (
	dynamicValueSchema = `package dynval_pwk

schema dynval

type AnyPayload union {
	Empty         = 1
	Text  string  = 2
	Dynamic value = 3
}

@root
type Envelope record {
	ID       uint64
	Data     value
	Optional ?value
	Items    []value
	Attrs    map[string]value
	Payload  AnyPayload
}
`
	dynamicValueSample = `package dynval_pwk

import "piko.sh/periwinkle/wire"

func sampleEnvelope() Envelope {
	optionalNull := wire.NullValue()
	return Envelope{
		ID: 42,
		Data: wire.MapValue(map[string]wire.Value{
			"flag":  wire.BoolValue(true),
			"neg":   wire.IntValue(-7),
			"pos":   wire.UintValue(99),
			"pi":    wire.FloatValue(3.5),
			"msg":   wire.StringValue("hello"),
			"raw":   wire.BytesValue([]byte{0xCA, 0xFE}),
			"empty": wire.NullValue(),
			"list":  wire.ListValue(wire.IntValue(1), wire.StringValue("two"), wire.MapValue(map[string]wire.Value{"k": wire.BoolValue(false)})),
		}),
		Optional: &optionalNull,
		Items:    []wire.Value{wire.NullValue(), wire.StringValue("item"), wire.BytesValue([]byte{1, 2, 3})},
		Attrs: map[string]wire.Value{
			"alpha": wire.UintValue(10),
			"beta":  wire.ListValue(wire.BoolValue(true)),
		},
		Payload: AnyPayloadDynamic{Value: wire.MapValue(map[string]wire.Value{"inner": wire.StringValue("ok")})},
	}
}
`
	dynamicValueRuntimeTest = `package dynval_pwk

import (
	"bytes"
	"errors"
	"testing"

	"piko.sh/periwinkle/wire"
)

func TestDynamicValueRoundTrip(t *testing.T) {
	input := sampleEnvelope()
	var encoder EnvelopeEncoder
	strict := wire.DefaultVerifyLimits()
	strict.Mode = wire.VerifyStrictCanonical
	encoder.SetLimits(&strict)

	frame, err := encoder.Encode(nil, &input)
	if err != nil {
		t.Fatalf("Encode: %v", err)
	}
	if diagnostic, err := VerifyEnvelopeDetailed(frame, &strict); err != nil {
		t.Fatalf("strict VerifyEnvelope: %v (%+v)", err, diagnostic)
	}

	view, err := OpenEnvelope(frame, &strict)
	if err != nil {
		t.Fatalf("OpenEnvelope: %v", err)
	}
	trusted, err := OpenEnvelopeTrustedFull(frame, nil)
	if err != nil {
		t.Fatalf("OpenEnvelopeTrustedFull: %v", err)
	}
	for _, current := range []EnvelopeView{view, trusted} {
		data := current.Data()
		if data.Kind() != wire.ValueMap || data.MapLen() != 8 {
			t.Fatalf("unexpected Data view: kind=%v len=%d", data.Kind(), data.MapLen())
		}
		raw, ok := data.FindMapKey("raw")
		if !ok {
			t.Fatal("missing raw")
		}
		if content, ok := raw.AsBytes(); !ok || !bytes.Equal(content, []byte{0xCA, 0xFE}) {
			t.Fatalf("unexpected raw bytes: %x %v", content, ok)
		}
		if optional, present := current.Optional(); !present || optional.Kind() != wire.ValueNull {
			t.Fatalf("Optional = (%v, %v), want (Null, true)", optional.Kind(), present)
		}
		if current.ItemsLen() != 3 || current.ItemsAt(0).Kind() != wire.ValueNull {
			t.Fatal("unexpected Items view")
		}
		if text, ok := current.ItemsAt(1).AsString(); !ok || text != "item" {
			t.Fatalf("ItemsAt(1) = (%q, %v)", text, ok)
		}
		alpha, ok := current.FindAttrs("alpha")
		if !ok {
			t.Fatal("missing alpha")
		}
		if number, ok := alpha.AsUint(); !ok || number != 10 {
			t.Fatalf("alpha = (%d, %v)", number, ok)
		}
		dynamic, ok := current.Payload().AsDynamic()
		if !ok {
			t.Fatal("missing Payload.Dynamic")
		}
		inner, ok := dynamic.FindMapKey("inner")
		if !ok {
			t.Fatal("missing inner")
		}
		if text, ok := inner.AsString(); !ok || text != "ok" {
			t.Fatalf("inner = (%q, %v)", text, ok)
		}
	}

	decoded := view.Decode()
	if decoded.Optional == nil || decoded.Optional.Kind() != wire.ValueNull {
		t.Fatalf("decoded Optional = %#v", decoded.Optional)
	}
	var reused Envelope
	var decoder EnvelopeDecoder
	view.DecodeInto(&reused, &decoder)
	if reused.ID != 42 || len(reused.Items) != 3 || len(reused.Attrs) != 2 {
		t.Fatalf("DecodeInto mismatch: %+v", reused)
	}

	allocations := testing.AllocsPerRun(100, func() {
		found, ok := view.Data().FindMapKey("pos")
		if !ok {
			t.Fatal("missing pos")
		}
		if number, ok := found.AsUint(); !ok || number != 99 {
			t.Fatal("bad pos")
		}
	})
	if allocations != 0 {
		t.Fatalf("ValueView lookup allocations = %v, want 0", allocations)
	}
}

func TestDynamicValueDepthLimit(t *testing.T) {
	deep := Envelope{
		ID:      1,
		Data:    wire.ListValue(wire.ListValue(wire.ListValue(wire.ListValue(wire.IntValue(7))))),
		Payload: AnyPayloadEmpty{},
	}
	tight := wire.DefaultVerifyLimits()
	tight.MaxDepth = 2
	encoder := NewEnvelopeEncoderWithLimits(&tight)
	if _, err := encoder.Encode(nil, &deep); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("deep encode = %v, want ErrLimitExceeded", err)
	}
	frame, err := EncodeEnvelope(nil, &deep)
	if err != nil {
		t.Fatalf("EncodeEnvelope: %v", err)
	}
	if err := VerifyEnvelope(frame, &tight); !errors.Is(err, wire.ErrLimitExceeded) {
		t.Fatalf("deep verify = %v, want ErrLimitExceeded", err)
	}
}
`
)

func writeDynamicValuePackage(t *testing.T, options Options, testFileName, runtimeTest string) string {
	t.Helper()
	files, err := generate(parseAndVetInline(t, dynamicValueSchema), options)
	require.NoError(t, err)
	directory := createTempConsumerModule(t)
	packageDirectory := writeGeneratedPackage(t, directory, "dynval", files)
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "sample_test.go"), []byte(dynamicValueSample), 0o600))
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, testFileName), []byte(runtimeTest), 0o600))
	return directory
}

func TestGeneratedDynamicValues(t *testing.T) {
	t.Parallel()
	directory := writeDynamicValuePackage(t, Options{EmitTests: true}, "dynval_runtime_test.go", dynamicValueRuntimeTest)
	runGoTest(t, directory, "./...")
}
