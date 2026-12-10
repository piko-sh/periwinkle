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

package main

import (
	"context"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
	"piko.sh/safedisk"

	"piko.sh/periwinkle"
)

const (
	testLineageV1 = `package order_pwk

schema order

type Currency enum uint8 {
	GBP = 0
	EUR = 1
}

@root
type Order record {
	OrderID     string
	AmountPence uint32
	Currency    Currency
	Coupon      string @since(1)
}
`
	testLineageV2 = `package order_pwk

schema order

type Currency enum uint8 {
	GBP = 0
	EUR = 1
	USD = 2
}

type Money struct {
	MinorUnits int64
	Currency   Currency
}

@root
type Order record {
	OrderID string
	Total   Money
	Coupon  string
}
`
	testLineageV2Evolved = `package order_pwk

schema order

type Currency enum uint8 {
	GBP = 0
	EUR = 1
	USD = 2
}

type Money struct {
	MinorUnits int64
	Currency   Currency
}

@root
type Order record {
	OrderID string
	Total   Money
	Coupon  string
	Channel string @since(1)
}
`
	testLineageV3 = `package order_pwk

schema order

type Currency enum uint8 {
	GBP = 0
	EUR = 1
	USD = 2
}

type Money struct {
	MinorUnits int64
	Currency   Currency
}

@root
type Order record {
	OrderID     string
	Total       Money
	CustomerKey string
	AuditNote   ?string @nullable @since(1)
}
`
)

func TestParseRevisionFilenameGrammar(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name        string
		wantVersion uint32
		wantOK      bool
	}{
		{name: "v1.pwk", wantVersion: 1, wantOK: true},
		{name: "v1_init.pwk", wantVersion: 1, wantOK: true},
		{name: "v10.pwk", wantVersion: 10, wantOK: true},
		{name: "v2_add-billing_2.pwk", wantVersion: 2, wantOK: true},
		{name: "v4294967295.pwk", wantVersion: 4294967295, wantOK: true},
		{name: "v0.pwk", wantVersion: 0, wantOK: false},
		{name: "v01.pwk", wantVersion: 0, wantOK: false},
		{name: "V1.pwk", wantVersion: 0, wantOK: false},
		{name: "001_init.pwk", wantVersion: 0, wantOK: false},
		{name: "draft.pwk", wantVersion: 0, wantOK: false},
		{name: "v1_.pwk", wantVersion: 0, wantOK: false},
		{name: "v1bad.pwk", wantVersion: 0, wantOK: false},
		{name: "v1.2.pwk", wantVersion: 0, wantOK: false},
		{name: "v1_bad.name.pwk", wantVersion: 0, wantOK: false},
		{name: "v4294967296.pwk", wantVersion: 0, wantOK: false},
		{name: "v.pwk", wantVersion: 0, wantOK: false},
		{name: ".pwk", wantVersion: 0, wantOK: false},
		{name: "v1.txt", wantVersion: 0, wantOK: false},
	}

	for _, testCase := range cases {
		t.Run(testCase.name, func(t *testing.T) {
			t.Parallel()
			version, ok := parseRevisionFilename(testCase.name)
			assert.Equal(t, testCase.wantOK, ok)
			assert.Equal(t, testCase.wantVersion, version)
		})
	}
}

func TestReadDirectoryBoundedAndLimit(t *testing.T) {
	t.Parallel()

	directory := t.TempDir()
	writeFixture(t, directory, "v1.pwk", testLineageV1)
	writeFixture(t, directory, "v2.pwk", testLineageV2)
	writeFixture(t, directory, "README.md", "docs")

	sandbox, err := openLineageSandbox("", directory)
	require.NoError(t, err)
	t.Cleanup(func() {
		require.NoError(t, sandbox.Close())
	})

	entries, err := readDirectoryBounded(t.Context(), sandbox, 3)
	require.NoError(t, err)
	assert.Len(t, entries, 3)

	_, err = readDirectoryBounded(t.Context(), sandbox, 2)
	require.ErrorIs(t, err, errTooManyDirectoryEntries)

	_, err = readDirectoryBounded(t.Context(), sandbox, 0)
	require.ErrorIs(t, err, errTooManyDirectoryEntries)
}

func TestCLILineageVetGenerateAndCompatibility(t *testing.T) {
	t.Parallel()

	workspace := t.TempDir()
	lineageDirectory := filepath.Join(workspace, "order")
	require.NoError(t, os.MkdirAll(lineageDirectory, 0o750))
	writeFixture(t, lineageDirectory, "v1_init.pwk", testLineageV1)
	writeFixture(t, lineageDirectory, "v2_money.pwk", testLineageV2)
	writeFixture(t, lineageDirectory, "v3_customer.pwk", testLineageV3)
	writeFixture(t, lineageDirectory, "README.md", "non-schema file ignored cleanly\n")
	require.NoError(t, os.MkdirAll(filepath.Join(lineageDirectory, "notes"), 0o750))

	code, _, stderr := runCLI([]string{"vet", "--lineage", lineageDirectory}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	code, _, stderr = runCLI([]string{"vet", lineageDirectory}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	code, _, stderr = runCLI([]string{"compatibility", "--lineage", lineageDirectory}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	code, _, stderr = runCLI([]string{"compatibility", lineageDirectory}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	outputDirectory := filepath.Join(workspace, "gen")
	code, _, stderr = runCLI([]string{
		"generate", "--root", workspace, "--lineage", "--out", "gen", "order",
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	_, err := os.Stat(filepath.Join(outputDirectory, "order_v1_pwk.go"))
	require.NoError(t, err)
	_, err = os.Stat(filepath.Join(outputDirectory, "order_v2_pwk.go"))
	require.NoError(t, err)
	_, err = os.Stat(filepath.Join(outputDirectory, "order_v3_pwk.go"))
	require.NoError(t, err)
	_, err = os.Stat(filepath.Join(outputDirectory, "order_lineage_pwk.go"))
	require.NoError(t, err)
	_, err = os.Stat(filepath.Join(outputDirectory, "order_json_pwk.go"))
	assert.ErrorIs(t, err, os.ErrNotExist)
	_, err = os.Stat(filepath.Join(outputDirectory, "order_pwk_test.go"))
	assert.ErrorIs(t, err, os.ErrNotExist)

	code, _, stderr = runCLI([]string{
		"generate", "--root", workspace, "--check", "--out", "gen", "order",
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	require.NoError(t, os.WriteFile(filepath.Join(outputDirectory, "order_lineage_pwk.go"), []byte("// stale\n"), 0o600))
	code, _, stderr = runCLI([]string{
		"generate", "--root", workspace, "--check", "--out", "gen", "order",
	}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "stale: order_lineage_pwk.go")

	code, diffOutput, _ := runCLI([]string{
		"generate", "--root", workspace, "--diff", "--out", "gen", "order",
	}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, diffOutput, "-// stale")

	optionalOutputDirectory := filepath.Join(workspace, "gen_opt")
	code, _, stderr = runCLI([]string{
		"generate",
		"--lineage",
		"--emit-tests",
		"--emit-json-inspect",
		"--pkg", "custom_orders",
		"--prefix", "custom_order",
		"--out", optionalOutputDirectory,
		lineageDirectory,
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	jsonBytes, err := os.ReadFile(filepath.Join(optionalOutputDirectory, "custom_order_json_pwk.go"))
	require.NoError(t, err)
	assert.Contains(t, string(jsonBytes), "package custom_orders")
	assert.Contains(t, string(jsonBytes), "InspectOrderJSON")
	assert.NotContains(t, string(jsonBytes), `"encoding/json"`)
	_, err = os.Stat(filepath.Join(optionalOutputDirectory, "custom_order_pwk_test.go"))
	require.NoError(t, err)
}

func writeLineageRevisions(t *testing.T, revisions ...string) string {
	t.Helper()
	directory := filepath.Join(t.TempDir(), "lineage")
	require.NoError(t, os.Mkdir(directory, 0o750))
	for index, source := range revisions {
		writeFixture(t, directory, fmt.Sprintf("v%d.pwk", index+1), source)
	}
	return directory
}

func TestGenerateLineagePackageOverrideKeepsWarnings(t *testing.T) {
	t.Parallel()

	lineage := writeLineageRevisions(t,
		"package widget_pwk\n\nschema widget\n\n@root\ntype Widget record {\n\tID uint64\n}\n",
		"package widget_pwk\n\nschema widget\n\n@root\ntype Widget record {\n\tID uint64\n\tName string\n}\n",
	)

	code, _, withoutOverride := runCLI([]string{"generate", "--lineage", "--out", filepath.Join(t.TempDir(), "a"), lineage}, "")
	require.Equal(t, exitSuccess, code, withoutOverride)
	require.Contains(t, withoutOverride, "[P064]")

	code, _, withOverride := runCLI([]string{"generate", "--lineage", "--pkg", "widget_pwk", "--out", filepath.Join(t.TempDir(), "b"), lineage}, "")
	require.Equal(t, exitSuccess, code, withOverride)
	assert.Contains(t, withOverride, "[P064]")
}

func TestLineagePackageOverrideForVetAndCompatibility(t *testing.T) {
	t.Parallel()

	lineage := writeLineageRevisions(t,
		"package first_pwk\n\nschema widget\n\n@root\ntype Widget record {\n\tID uint64\n}\n",
		"package second_pwk\n\nschema widget\n\n@root\ntype Widget record {\n\tID string\n}\n",
	)

	code, _, stderr := runCLI([]string{"generate", "--lineage", "--pkg", "common_pwk", "--out", filepath.Join(t.TempDir(), "out"), lineage}, "")
	require.Equal(t, exitSuccess, code, stderr)

	for _, arguments := range [][]string{
		{"vet", "--lineage", "--pkg", "common_pwk", lineage},
		{"vet", "--pkg", "common_pwk", lineage},
		{"compatibility", "--lineage", "--pkg", "common_pwk", lineage},
		{"compatibility", "--pkg", "common_pwk", lineage},
		{"compatibility", "--lineage", "--pkg", "common_pwk", lineage, lineage},
	} {
		code, _, stderr = runCLI(arguments, "")
		assert.Equal(t, exitSuccess, code, "%v: %s", arguments, stderr)
	}

	code, _, stderr = runCLI([]string{"vet", "--lineage", lineage}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "[P062]")

	for _, command := range []string{"vet", "compatibility"} {
		code, _, stderr = runCLI([]string{command, "--lineage", "--pkg", "not a package", lineage}, "")
		assert.Equal(t, exitUsage, code)
		assert.Contains(t, stderr, "invalid package name")
	}

	schemaPath := writeFixture(t, t.TempDir(), "widget.pwk", testSchemaV0)
	code, _, stderr = runCLI([]string{"vet", "--pkg", "common_pwk", schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, "--pkg applies only to a lineage")
	code, _, stderr = runCLI([]string{"compatibility", "--pkg", "common_pwk", schemaPath, schemaPath}, "")
	assert.Equal(t, exitUsage, code)
	assert.Contains(t, stderr, "--pkg applies only to lineage")
}

func TestCLILineageCompatibilityCompareGate(t *testing.T) {
	t.Parallel()

	workspace := t.TempDir()
	oldDirectory := filepath.Join(workspace, "old")
	newValidDirectory := filepath.Join(workspace, "new_valid")
	newDeletedDirectory := filepath.Join(workspace, "new_deleted")
	newBrokenDirectory := filepath.Join(workspace, "new_broken")
	for _, directory := range []string{oldDirectory, newValidDirectory, newDeletedDirectory, newBrokenDirectory} {
		require.NoError(t, os.MkdirAll(directory, 0o750))
	}

	writeFixture(t, oldDirectory, "v1.pwk", testLineageV1)
	writeFixture(t, oldDirectory, "v2.pwk", testLineageV2)

	writeFixture(t, newValidDirectory, "v1.pwk", testLineageV1)
	writeFixture(t, newValidDirectory, "v2.pwk", testLineageV2Evolved)
	writeFixture(t, newValidDirectory, "v3.pwk", testLineageV3)

	code, _, stderr := runCLI([]string{"compatibility", oldDirectory, newValidDirectory}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	code, _, stderr = runCLI([]string{"compatibility", "--lineage", oldDirectory, newValidDirectory}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	writeFixture(t, newDeletedDirectory, "v2.pwk", testLineageV2)
	writeFixture(t, newDeletedDirectory, "v3.pwk", testLineageV3)
	code, _, stderr = runCLI([]string{"compatibility", "--lineage", oldDirectory, newDeletedDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "published revision V1")

	writeFixture(t, newBrokenDirectory, "v1.pwk", strings.ReplaceAll(testLineageV1, "AmountPence uint32", "AmountPence int64"))
	writeFixture(t, newBrokenDirectory, "v2.pwk", testLineageV2)
	code, _, stderr = runCLI([]string{"compatibility", "--lineage", oldDirectory, newBrokenDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "[P08")
}

func TestCLILineageHostileDirectoriesAndCaps(t *testing.T) {
	t.Parallel()

	workspace := t.TempDir()
	outside := t.TempDir()

	emptyDirectory := filepath.Join(workspace, "empty")
	require.NoError(t, os.MkdirAll(emptyDirectory, 0o750))
	code, _, stderr := runCLI([]string{"vet", "--lineage", emptyDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, errEmptyLineageDirectory.Error())

	badNameDirectory := filepath.Join(workspace, "badname")
	require.NoError(t, os.MkdirAll(badNameDirectory, 0o750))
	writeFixture(t, badNameDirectory, "v1.pwk", testLineageV1)
	writeFixture(t, badNameDirectory, "draft.pwk", testLineageV2)
	code, _, stderr = runCLI([]string{"vet", "--lineage", badNameDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, errInvalidRevisionFilename.Error())

	duplicateDirectory := filepath.Join(workspace, "dup")
	require.NoError(t, os.MkdirAll(duplicateDirectory, 0o750))
	writeFixture(t, duplicateDirectory, "v1.pwk", testLineageV1)
	writeFixture(t, duplicateDirectory, "v1_init.pwk", testLineageV2)
	code, _, stderr = runCLI([]string{"vet", "--lineage", duplicateDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "duplicate lineage revision version")

	gapDirectory := filepath.Join(workspace, "gap")
	require.NoError(t, os.MkdirAll(gapDirectory, 0o750))
	writeFixture(t, gapDirectory, "v1.pwk", testLineageV1)
	writeFixture(t, gapDirectory, "v3.pwk", testLineageV3)
	code, _, stderr = runCLI([]string{"vet", "--lineage", gapDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "must be contiguous")

	retiredDirectory := filepath.Join(workspace, "retired")
	require.NoError(t, os.MkdirAll(retiredDirectory, 0o750))
	writeFixture(t, retiredDirectory, "v2.pwk", testLineageV2)
	writeFixture(t, retiredDirectory, "v3.pwk", testLineageV3)
	code, _, stderr = runCLI([]string{"vet", "--lineage", retiredDirectory}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	directoryAsFile := filepath.Join(workspace, "dir_as_pwk")
	require.NoError(t, os.MkdirAll(filepath.Join(directoryAsFile, "v1.pwk"), 0o750))
	code, _, stderr = runCLI([]string{"vet", "--lineage", directoryAsFile}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, errNotRegularFile.Error())

	limitDirectory := filepath.Join(workspace, "caps")
	require.NoError(t, os.MkdirAll(limitDirectory, 0o750))
	writeFixture(t, limitDirectory, "v1.pwk", testLineageV1)
	writeFixture(t, limitDirectory, "v2.pwk", testLineageV2)
	writeFixture(t, limitDirectory, "extra.txt", "counts toward max-dir-entries\n")

	code, _, stderr = runCLI([]string{"vet", "--lineage", "--max-dir-entries", "2", limitDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, errTooManyDirectoryEntries.Error())

	code, _, stderr = runCLI([]string{"vet", "--lineage", "--max-revisions", "1", limitDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, "exceeds limit")

	code, _, stderr = runCLI([]string{"vet", "--lineage", "--max-bytes", "32", limitDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, errInputTooLarge.Error())

	totalByteLimit := len(testLineageV1) + 10
	code, _, stderr = runCLI([]string{"vet", "--lineage", "--max-total-bytes", fmt.Sprintf("%d", totalByteLimit), limitDirectory}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, errInputTooLarge.Error())

	regularFile := writeFixture(t, workspace, "single.pwk", testLineageV1)
	for _, command := range [][]string{
		{"vet", "--lineage", regularFile},
		{"generate", "--lineage", "--out", filepath.Join(workspace, "out"), regularFile},
		{"compatibility", "--lineage", regularFile},
	} {
		code, _, stderr = runCLI(command, "")
		assert.Equal(t, exitFailure, code, "cmd=%v stderr=%s", command, stderr)
		assert.Contains(t, stderr, errNotDirectory.Error())
	}

	for _, command := range [][]string{
		{"vet", limitDirectory, regularFile},
		{"generate", "--out", filepath.Join(workspace, "out"), limitDirectory, regularFile},
		{"compatibility", limitDirectory, regularFile},
	} {
		code, _, _ = runCLI(command, "")
		assert.Equal(t, exitUsage, code, "cmd=%v", command)
	}

	for _, command := range [][]string{
		{"vet", "--max-revisions", "0", limitDirectory},
		{"vet", "--max-dir-entries", "0", limitDirectory},
		{"vet", "--max-total-bytes", "0", limitDirectory},
		{"vet", "--lineage", limitDirectory, retiredDirectory},
		{"generate", "--lineage", limitDirectory, retiredDirectory},
		{"compatibility", limitDirectory, retiredDirectory, emptyDirectory},
	} {
		code, _, _ = runCLI(command, "")
		assert.Equal(t, exitUsage, code, "cmd=%v", command)
	}

	outsideLineage := filepath.Join(outside, "escaped")
	require.NoError(t, os.MkdirAll(outsideLineage, 0o750))
	writeFixture(t, outsideLineage, "v1.pwk", testLineageV1)
	code, _, stderr = runCLI([]string{"vet", "--root", workspace, "--lineage", outsideLineage}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, safedisk.ErrPathNotAllowed.Error())

	code, _, stderr = runCLI([]string{"vet", "--root", workspace, "--lineage", "../escaped"}, "")
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, stderr, safedisk.ErrPathNotAllowed.Error())

	if runtime.GOOS != "wasip1" && runtime.GOOS != "js" {
		outsideSecret := writeFixture(t, outside, "secret.pwk", testLineageV1)
		symlinkFileDirectory := filepath.Join(workspace, "sym_file")
		require.NoError(t, os.MkdirAll(symlinkFileDirectory, 0o750))
		require.NoError(t, os.Symlink(outsideSecret, filepath.Join(symlinkFileDirectory, "v1.pwk")))

		code, _, stderr = runCLI([]string{"vet", "--lineage", symlinkFileDirectory}, "")
		assert.Equal(t, exitFailure, code, "stderr: %s", stderr)

		code, _, stderr = runCLI([]string{"vet", "--root", workspace, "--lineage", "sym_file"}, "")
		assert.Equal(t, exitFailure, code, "stderr: %s", stderr)

		symlinkDirectoryPath := filepath.Join(workspace, "sym_dir")
		require.NoError(t, os.Symlink(outsideLineage, symlinkDirectoryPath))

		code, _, stderr = runCLI([]string{"vet", "--lineage", symlinkDirectoryPath}, "")
		assert.Equal(t, exitFailure, code, "stderr: %s", stderr)

		code, _, stderr = runCLI([]string{"vet", "--root", workspace, "--lineage", "sym_dir"}, "")
		assert.Equal(t, exitFailure, code, "stderr: %s", stderr)

		hardlinkDirectory := filepath.Join(workspace, "hardlink_dir")
		require.NoError(t, os.MkdirAll(hardlinkDirectory, 0o750))
		originalFile := writeFixture(t, hardlinkDirectory, "v1.pwk", testLineageV1)
		extraLink := filepath.Join(workspace, "extra_hardlink.pwk")
		require.NoError(t, os.Link(originalFile, extraLink))
		code, _, stderr = runCLI([]string{"vet", "--lineage", hardlinkDirectory}, "")
		assert.Equal(t, exitFailure, code, "stderr: %s", stderr)
		require.NoError(t, os.Remove(extraLink))
	}
}

func TestCLIGenerateLineageCompileUpcastAndMatch(t *testing.T) {
	if runtime.GOOS == "wasip1" || runtime.GOOS == "js" {
		t.Skip("subprocess go test is unavailable on wasm")
	}
	t.Parallel()

	repositoryRoot, err := filepath.Abs(filepath.Join("..", ".."))
	require.NoError(t, err)
	fixtureDirectory := filepath.Join(repositoryRoot, "internal", "codegen", "testdata", "lineages", "billing_event")

	code, _, stderr := runCLI([]string{"vet", "--lineage", fixtureDirectory}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	moduleDirectory := t.TempDir()
	packageDirectory := filepath.Join(moduleDirectory, "billingevent_pwk")
	code, _, stderr = runCLI([]string{
		"generate",
		"--lineage",
		"--emit-tests",
		"--emit-json-inspect",
		"--out", packageDirectory,
		fixtureDirectory,
	}, "")
	require.Equal(t, exitSuccess, code, "stderr: %s", stderr)

	moduleDefinition := fmt.Sprintf("module example.com/billinge2e\n\ngo 1.27\n\nrequire piko.sh/periwinkle v0.0.0\n\nreplace piko.sh/periwinkle => %s\n", filepath.ToSlash(repositoryRoot))
	require.NoError(t, os.WriteFile(filepath.Join(moduleDirectory, "go.mod"), []byte(moduleDefinition), 0o600))

	lineageTestSource := `package billingevent_pwk

import (
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"testing"

	"piko.sh/periwinkle/wire"
)

type billingUpcaster struct{}

func (billingUpcaster) UpcastV1ToV2(previous BillingEventV1) (BillingEventV2, error) {
	return BillingEventV2{
		EventID:    previous.EventID,
		CustomerID: previous.CustomerID,
		Total: MoneyV2{
			MinorUnits: int64(previous.AmountPence),
			Currency:   CurrencyV2(previous.Currency),
		},
		Status:         BillingStatusV2(previous.Status),
		PromoCode:      previous.PromoCode,
		IdempotencyKey: "v1:" + previous.EventID,
	}, nil
}

func (billingUpcaster) UpcastV2ToV3(previous BillingEventV2) (BillingEventV3, error) {
	return BillingEventV3{
		EventID:        previous.EventID,
		AccountKey:     fmt.Sprintf("cust-%d", previous.CustomerID),
		Total:          MoneyV3{MinorUnits: previous.Total.MinorUnits, Currency: CurrencyV3(previous.Total.Currency)},
		Status:         BillingStatusV3(previous.Status),
		PromoCode:      previous.PromoCode,
		IdempotencyKey: previous.IdempotencyKey,
		Receipt:        ReceiptV3Code{Value: "RC-" + previous.EventID},
		AuditNote:      new("migrated-from-v2"),
	}, nil
}

func TestEndToEndUpcastMatchJSONAndRejectUnknownID(t *testing.T) {
	limits := new(wire.DefaultVerifyLimits())
	upcaster := billingUpcaster{}

	v1Wire, err := EncodeBillingEventV1(nil, &BillingEventV1{
		EventID:     "evt-100",
		CustomerID:  42,
		AmountPence: 1999,
		Currency:    CurrencyV1GBP,
		Status:      BillingStatusV1Settled,
		PromoCode:   "SPRING26",
	}, wire.WithChecksum(true))
	if err != nil {
		t.Fatalf("encode V1: %v", err)
	}

	v2Wire, err := EncodeBillingEventV2(nil, &BillingEventV2{
		EventID:    "evt-200",
		CustomerID: 77,
		Total:      MoneyV2{MinorUnits: 4500, Currency: CurrencyV2EUR},
		Status:     BillingStatusV2Refunded,
		PromoCode:  "AUTUMN",
		IdempotencyKey: "idem-200",
	}, wire.WithChecksum(true))
	if err != nil {
		t.Fatalf("encode V2: %v", err)
	}

	v3Wire, err := EncodeBillingEvent(nil, &BillingEvent{
		EventID:        "evt-300",
		AccountKey:     "cust-999",
		Total:          Money{MinorUnits: 8900, Currency: CurrencyJPY},
		Status:         BillingStatusDisputed,
		PromoCode:      "VIP",
		IdempotencyKey: "idem-300",
		Receipt:        ReceiptPayload{Value: []byte{0xde, 0xad, 0xbe, 0xef}},
		AuditNote:      new("verified"),
	}, wire.WithChecksum(true))
	if err != nil {
		t.Fatalf("encode V3: %v", err)
	}

	upgradedFromV1, err := DecodeBillingEventWithUpcaster(v1Wire, limits, upcaster)
	if err != nil {
		t.Fatalf("decode V1->V3: %v", err)
	}
	if upgradedFromV1.EventID != "evt-100" ||
		upgradedFromV1.AccountKey != "cust-42" ||
		upgradedFromV1.Total.MinorUnits != 1999 ||
		upgradedFromV1.Total.Currency != CurrencyGBP ||
		upgradedFromV1.PromoCode != "SPRING26" ||
		upgradedFromV1.IdempotencyKey != "v1:evt-100" ||
		upgradedFromV1.AuditNote == nil || *upgradedFromV1.AuditNote != "migrated-from-v2" {
		t.Fatalf("unexpected V1->V3 DTO: %+v", upgradedFromV1)
	}

	openedFromV1, err := OpenBillingEventWithUpcaster(v1Wire, limits, upcaster)
	if err != nil {
		t.Fatalf("open V1->V3: %v", err)
	}
	if openedFromV1.AccountKey() != "cust-42" || openedFromV1.Total().MinorUnits() != 1999 {
		t.Fatalf("unexpected V1->V3 view")
	}

	upgradedFromV2, err := DecodeBillingEventWithUpcaster(v2Wire, limits, upcaster)
	if err != nil {
		t.Fatalf("decode V2->V3: %v", err)
	}
	if upgradedFromV2.AccountKey != "cust-77" || upgradedFromV2.IdempotencyKey != "idem-200" {
		t.Fatalf("unexpected V2->V3 DTO: %+v", upgradedFromV2)
	}
	decodedV3, err := DecodeBillingEventWithUpcaster(v3Wire, limits, upcaster)
	if err != nil {
		t.Fatalf("decode V3: %v", err)
	}
	if decodedV3.AccountKey != "cust-999" || decodedV3.AuditNote == nil || *decodedV3.AuditNote != "verified" {
		t.Fatalf("unexpected V3 DTO: %+v", decodedV3)
	}

	seen := make([]string, 0, 3)
	matcher := BillingEventMatcher{
		OnV1: func(view BillingEventV1View) error {
			seen = append(seen, "V1:"+view.EventID()+":"+view.PromoCode())
			return nil
		},
		OnV2: func(view BillingEventV2View) error {
			seen = append(seen, "V2:"+view.EventID()+":"+view.IdempotencyKey())
			return nil
		},
		OnV3: func(view BillingEventV3View) error {
			seen = append(seen, "V3:"+view.EventID()+":"+view.AccountKey())
			return nil
		},
	}
	for _, payload := range [][]byte{v1Wire, v2Wire, v3Wire} {
		if err := MatchBillingEvent(payload, limits, matcher); err != nil {
			t.Fatalf("match: %v", err)
		}
	}
	if len(seen) != 3 || seen[0] != "V1:evt-100:SPRING26" || seen[1] != "V2:evt-200:idem-200" || seen[2] != "V3:evt-300:cust-999" {
		t.Fatalf("unexpected Match results: %v", seen)
	}

	for _, payload := range [][]byte{v1Wire, v2Wire, v3Wire} {
		rawJSON, inspectErr := InspectBillingEventJSON(payload, limits)
		if inspectErr != nil {
			t.Fatalf("inspect JSON: %v", inspectErr)
		}
		if !json.Valid(rawJSON) {
			t.Fatalf("invalid JSON emitted: %s", string(rawJSON))
		}
	}

	// Recompute the checksum so verification reaches the schema check.
	unknownWire := append([]byte(nil), v3Wire...)
	binary.LittleEndian.PutUint64(unknownWire[16:24], 0xdeadbeefcafebabe)
	for index := 32; index < 48; index++ {
		unknownWire[index] ^= 0xA5
	}
	binary.LittleEndian.PutUint32(unknownWire[24:28], wire.ComputeCRC32C(unknownWire))

	if err := VerifyBillingEvent(unknownWire, limits); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("VerifyBillingEvent expected ErrSchemaMismatch, got %v", err)
	}
	if revision, _, err := DetectBillingEventRevision(unknownWire, limits); !errors.Is(err, wire.ErrSchemaMismatch) || revision != BillingEventRevisionUnknown {
		t.Fatalf("DetectBillingEventRevision expected ErrSchemaMismatch, got revision=%v err=%v", revision, err)
	}
	if err := MatchBillingEvent(unknownWire, limits, matcher); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("MatchBillingEvent expected ErrSchemaMismatch, got %v", err)
	}
	if _, err := DecodeBillingEventWithUpcaster(unknownWire, limits, upcaster); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("DecodeBillingEventWithUpcaster expected ErrSchemaMismatch, got %v", err)
	}
	if _, err := OpenBillingEventWithUpcaster(unknownWire, limits, upcaster); !errors.Is(err, wire.ErrSchemaMismatch) {
		t.Fatalf("OpenBillingEventWithUpcaster expected ErrSchemaMismatch, got %v", err)
	}
}
`
	require.NoError(t, os.WriteFile(filepath.Join(packageDirectory, "lineage_e2e_test.go"), []byte(lineageTestSource), 0o600))

	command := exec.CommandContext(t.Context(), "go", "test", "-mod=mod", "-v", "./...")
	command.Dir = moduleDirectory
	command.Env = append(os.Environ(), "GOWORK=off")
	output, testErr := command.CombinedOutput()
	require.NoError(t, testErr, "generated lineage module tests failed:\n%s", string(output))
	assert.Contains(t, string(output), "TestEndToEndUpcastMatchJSONAndRejectUnknownID")
	assert.Contains(t, string(output), "PASS")
}

func TestLineageLibraryFailuresAreInternal(t *testing.T) {
	t.Parallel()

	var report strings.Builder
	assert.Equal(t, exitInternal, reportLineageDiagnostics(t.Context(), nil, &report))
	assert.Contains(t, report.String(), periwinkle.ErrNilLineage.Error())

	published := []periwinkle.LineageRevision{{Schema: nil, Version: 1}}
	report.Reset()
	code := checkPreservedRevisions(t.Context(), published, map[uint32]*periwinkle.Schema{1: nil}, "old", "new", &report)
	assert.Equal(t, exitInternal, code)
	assert.Contains(t, report.String(), periwinkle.ErrNilSchema.Error())

	report.Reset()
	code = checkPreservedRevisions(t.Context(), published, map[uint32]*periwinkle.Schema{}, "old", "new", &report)
	assert.Equal(t, exitFailure, code)
	assert.Contains(t, report.String(), "published revision V1 from old is missing in new")

	cancelled, cancel := context.WithCancel(t.Context())
	cancel()
	assert.Equal(t, exitInternal, checkPreservedRevisions(cancelled, published, nil, "old", "new", io.Discard))
}
