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

//rocq:generator *periwinkle.Lineage generateCheckedLineage inputs=all
//rocq:generator []periwinkle.GenerateOption generateCheckOptions inputs=all
//rocq:generator []periwinkle.LineageRevision generatePublishedRevisions inputs=all
//rocq:generator map[uint32]*periwinkle.Schema generateProposedRevisions inputs=all
//rocq:generator io.Writer generateLineageWriter inputs=all
//rocq:generator []discoveredRevision generateDiscovered inputs=all
//rocq:generator safedisk.FileHandle generateDirectoryHandle inputs=all
//rocq:generator fs.DirEntry generateLineageEntry inputs=all
package main

import (
	"bytes"
	"cmp"
	"context"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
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

func generateLineageWriter(discard bool) io.Writer {
	if discard {
		return io.Discard
	}
	return &bytes.Buffer{}
}

func checkedRevisionSchema(source string) *periwinkle.Schema {
	parsed, err := periwinkle.Parse([]byte(source))
	if err != nil {
		panic(err)
	}
	return parsed
}

func generatePublishedRevisions(mode uint8) []periwinkle.LineageRevision {
	switch mode % 4 {
	case 0:
		return nil
	case 1:
		return []periwinkle.LineageRevision{{Version: 1}}
	case 2:
		return []periwinkle.LineageRevision{{Version: 1, Schema: checkedRevisionSchema(probeCLISchemaV1)}}
	default:
		return []periwinkle.LineageRevision{{Version: 1, Schema: checkedRevisionSchema(probeCLISchemaV1)}, {Version: 2, Schema: checkedRevisionSchema(probeCLISchemaV2Breaking)}}
	}
}

func generateProposedRevisions(mode uint8) map[uint32]*periwinkle.Schema {
	switch mode % 6 {
	case 0:
		return nil
	case 1:
		return map[uint32]*periwinkle.Schema{1: nil}
	case 2:
		return map[uint32]*periwinkle.Schema{1: checkedRevisionSchema(probeCLISchemaV1)}
	case 3:
		return map[uint32]*periwinkle.Schema{1: checkedRevisionSchema(probeCLISchemaV2Breaking)}
	case 5:
		return map[uint32]*periwinkle.Schema{2: checkedRevisionSchema(probeCLISchemaV2Breaking)}
	default:
		return map[uint32]*periwinkle.Schema{1: checkedRevisionSchema(probeCLISchemaV1), 2: checkedRevisionSchema(probeCLISchemaV2Breaking)}
	}
}

func generateCheckedLineage(mode uint8) *periwinkle.Lineage {
	switch mode % 4 {
	case 0:
		return nil
	case 1:
		return &periwinkle.Lineage{}
	}
	revisions := generatePublishedRevisions(2)
	if mode%4 == 3 {
		otherPackage := strings.Replace(probeCLISchemaV1, "cli_pwk", "another_pwk", 1)
		revisions = append(revisions, periwinkle.LineageRevision{Version: 2, Schema: checkedRevisionSchema(otherPackage)})
	}
	lineage, err := periwinkle.NewLineage(revisions)
	if err != nil {
		panic(err)
	}
	return lineage
}

func generateCheckOptions(mode uint8) []periwinkle.GenerateOption {
	switch mode % 3 {
	case 0:
		return nil
	case 1:
		return []periwinkle.GenerateOption{periwinkle.WithPackageOverride("combined_pwk")}
	default:
		return []periwinkle.GenerateOption{nil, periwinkle.WithEmitJSONInspect(true), periwinkle.WithPackageOverride("combined_pwk")}
	}
}

type cancelOnLineageWrite struct {
	out    bytes.Buffer
	cancel context.CancelFunc
	writes int
}

func (w *cancelOnLineageWrite) Write(data []byte) (int, error) {
	w.writes++
	w.cancel()
	return w.out.Write(data)
}

func TestLineageExitCancellation(t *testing.T) {
	t.Parallel()
	for _, scenario := range []string{"diagnostic", "warning", "missing", "breaking", "empty"} {
		t.Run(scenario, func(t *testing.T) {
			t.Parallel()
			ctx, cancel := context.WithCancel(t.Context())
			defer cancel()
			writer := &cancelOnLineageWrite{cancel: cancel}
			var code int
			switch scenario {
			case "diagnostic":
				code = reportLineageDiagnostics(ctx, generateCheckedLineage(3), writer)
			case "warning":
				code = reportLineageDiagnostics(ctx, generateCheckedLineage(3), writer, generateCheckOptions(1)...)
			case "missing":
				code = checkPreservedRevisions(ctx, generatePublishedRevisions(2), nil, "old", "new", writer)
			case "breaking":
				code = checkPreservedRevisions(ctx, generatePublishedRevisions(2), generateProposedRevisions(3), "old", "new", writer)
			case "empty":
				cancel()
				code = checkPreservedRevisions(ctx, nil, nil, "old", "new", writer)
			}
			require.Equal(t, exitInternal, code, "diagnostics=%q", writer.out.String())
			require.Error(t, ctx.Err())
			if scenario != "empty" {
				require.NotZero(t, writer.out.Len())
				require.Equal(t, 1, writer.writes)
			}
		})
	}
}

//rocq:ensures result claim=P-CLI-EXIT
func probeLineageDiagnosticExit(shape, setting uint8) bool {
	ctx := context.Background()
	var stderr bytes.Buffer
	options := generateCheckOptions(setting)
	result := reportLineageDiagnostics(ctx, generateCheckedLineage(shape), &stderr, options...)
	switch shape % 4 {
	case 0:
		return result == exitInternal && strings.Contains(stderr.String(), periwinkle.ErrNilLineage.Error())
	case 1:
		return result == exitInternal && strings.Contains(stderr.String(), periwinkle.ErrEmptyLineage.Error())
	case 3:
		if !strings.Contains(stderr.String(), "P064") {
			return false
		}
		if len(options) == 0 {
			return result == exitFailure && strings.Contains(stderr.String(), "P062")
		}
		return result == exitSuccess && !strings.Contains(stderr.String(), "P062")
	}
	return result == exitSuccess && stderr.Len() == 0
}

//rocq:ensures result claim=P-CLI-EXIT
func probePreservedExit(shape, proposal uint8) bool {
	ctx := context.Background()
	var stderr bytes.Buffer
	result := checkPreservedRevisions(ctx, generatePublishedRevisions(shape), generateProposedRevisions(proposal), "old", "new", &stderr)
	published, proposed := shape%4, proposal%6
	switch {
	case published == 0:
		return result == exitSuccess && stderr.Len() == 0
	case proposed == 0 || proposed == 5:
		return result == exitFailure && strings.Contains(stderr.String(), "published revision V1")
	case published == 1 || proposed == 1:
		return result == exitInternal && strings.Contains(stderr.String(), periwinkle.ErrNilSchema.Error())
	case proposed == 3:
		return result == exitFailure && strings.Contains(stderr.String(), "V1: ") && strings.Contains(stderr.String(), "P088")
	case published == 3 && proposed != 4:
		return result == exitFailure && strings.Contains(stderr.String(), "published revision V2")
	default:
		return result == exitSuccess && stderr.Len() == 0
	}
}

func TestLineageExitContract(t *testing.T) {
	t.Parallel()
	for shape := range uint8(4) {
		for setting := range uint8(3) {
			assert.True(t, probeLineageDiagnosticExit(shape, setting), "diagnostic shape=%d options=%d", shape, setting)
		}
		for proposal := range uint8(6) {
			assert.True(t, probePreservedExit(shape, proposal), "preservation shape=%d proposal=%d", shape, proposal)
		}
	}
}

func generateRevisionFilename(name string, version uint32, canonical bool) string {
	if !canonical {
		return name
	}
	return "v" + strconv.FormatUint(uint64(max(1, version)), 10) + "_stable.pwk"
}

//rocq:ensures result claim=P-LINEAGE-CONFINEMENT
func probeRevisionNames(version uint32) bool {
	expected := max(1, version)
	name := generateRevisionFilename("", version, true)
	parsed, valid := parseRevisionFilename(name)
	if !valid || parsed != expected {
		return false
	}
	for _, invalid := range []string{"v0.pwk", "v4294967296.pwk", "v1_.pwk", name + ".bad", "v1_!.pwk"} {
		if got, ok := parseRevisionFilename(invalid); ok || got != 0 {
			return false
		}
	}
	return true
}

func TestLineageRevisionNames(t *testing.T) {
	t.Parallel()
	for _, version := range []uint32{0, 1, 2, 9, 10, 99, 100, 1 << 31, ^uint32(0)} {
		require.True(t, probeRevisionNames(version), "revision=%d", version)
	}
}

type lineageReadSandbox struct {
	safedisk.Sandbox
	dir   *lineageReadHandle
	opens int
}

func (s *lineageReadSandbox) Open(name string) (safedisk.FileHandle, error) {
	s.opens++
	if name != "." {
		return nil, fs.ErrInvalid
	}
	return s.dir, nil
}

type lineageReadHandle struct {
	safedisk.FileHandle
	entries           []fs.DirEntry
	failure, closeErr error
	cancel, onClose   context.CancelFunc
	reads, closed     int
	stalled           bool
}

func (h *lineageReadHandle) ReadDir(limit int) ([]fs.DirEntry, error) {
	h.reads++
	if limit <= 0 {
		return nil, fs.ErrInvalid
	}
	if h.cancel != nil {
		h.cancel()
	}
	if h.stalled {
		return nil, nil
	}
	if len(h.entries) == 0 {
		return nil, h.failure
	}
	batch := h.entries[:1]
	h.entries = h.entries[1:]
	if len(h.entries) == 0 {
		return batch, h.failure
	}
	return batch, nil
}

func (h *lineageReadHandle) Close() error {
	h.closed++
	if h.onClose != nil {
		h.onClose()
	}
	return h.closeErr
}

type lineageEntry struct {
	fs.DirEntry
	filename string
}

func (entry lineageEntry) Name() string      { return entry.filename }
func (entry lineageEntry) Type() fs.FileMode { return 0 }
func (entry lineageEntry) IsDir() bool       { return false }

func TestCLILineageReadReceipts(t *testing.T) {
	t.Parallel()
	for _, test := range []struct {
		name                       string
		failure, closeErr, want    error
		limit                      int
		cancel, stalled, malformed bool
	}{
		{name: "short", failure: io.EOF, limit: 2},
		{name: "wide", failure: io.EOF, limit: math.MaxInt},
		{name: "wrapped", failure: fmt.Errorf("read: %w", io.EOF), limit: 2},
		{name: "exceeds", failure: io.EOF, limit: 1, want: errTooManyDirectoryEntries},
		{name: "error", failure: io.ErrUnexpectedEOF, limit: 2, want: io.ErrUnexpectedEOF},
		{name: "joined", failure: errors.Join(io.EOF, io.ErrUnexpectedEOF), limit: 2, want: io.ErrUnexpectedEOF},
		{name: "close", failure: io.EOF, closeErr: io.ErrClosedPipe, limit: 2, want: io.ErrClosedPipe},
		{name: "both", failure: io.ErrUnexpectedEOF, closeErr: io.ErrClosedPipe, limit: 2, want: io.ErrUnexpectedEOF},
		{name: "cancel", failure: io.EOF, cancel: true, limit: 2, want: context.Canceled},
		{name: "stalled", stalled: true, limit: 2, want: io.ErrNoProgress},
		{name: "malformed", failure: io.EOF, malformed: true, limit: 2, want: fs.ErrInvalid},
	} {
		t.Run(test.name, func(t *testing.T) {
			t.Parallel()
			ctx, cancel := context.WithCancel(t.Context())
			defer cancel()
			h := &lineageReadHandle{failure: test.failure, closeErr: test.closeErr, stalled: test.stalled, entries: []fs.DirEntry{lineageEntry{filename: "v1.pwk"}, lineageEntry{filename: "v2.pwk"}}}
			if test.cancel {
				h.entries = h.entries[:1]
				h.cancel = cancel
			}
			if test.malformed {
				h.entries[1] = nil
			}
			sandbox := &lineageReadSandbox{dir: h}
			entries, err := readDirectoryBounded(ctx, sandbox, test.limit)
			assert.Equal(t, 1, sandbox.opens, "opens")
			assert.Equal(t, 1, h.closed, "closes")
			assert.LessOrEqual(t, h.reads, 100, "reads")
			if test.want == nil {
				require.NoError(t, err)
				require.Len(t, entries, 2)
				assert.Equal(t, "v2.pwk", entries[1].Name())
				return
			}
			assert.Nil(t, entries)
			assert.ErrorIs(t, err, test.want)
			if test.closeErr != nil {
				assert.ErrorIs(t, err, test.closeErr)
			}
		})
	}
}

func TestCLILineageInvalidRevisionCap(t *testing.T) {
	t.Parallel()
	for _, limit := range []int{-1, 0} {
		sandbox := &lineageReadSandbox{dir: &lineageReadHandle{failure: io.EOF}}
		list, err := discoverLineageRevisions(t.Context(), sandbox, 2, limit)
		assert.Nil(t, list, "limit=%d", limit)
		assert.ErrorIs(t, err, periwinkle.ErrTooManyRevisions, "limit=%d", limit)
		assert.Zero(t, sandbox.opens, "limit=%d", limit)
	}
}

func generateDiscovered(mask uint16, nearLimit bool) []discoveredRevision {
	version := uint32(1)
	if nearLimit {
		version = math.MaxUint32 - 3
	}
	out := make([]discoveredRevision, 0, 8)
	for i := range 8 {
		digit := (mask >> (2 * i)) & 3
		if digit == 0 {
			continue
		}
		out = append(out, discoveredRevision{name: strconv.Itoa(i), version: version + uint32(digit)})
	}
	return out
}

//rocq:ensures result claim=P-LINEAGE-CONFINEMENT
func probeCLILineageOrder(mask uint16, nearLimit bool) bool {
	entries := generateDiscovered(mask, nearLimit)
	var counts [4]int
	for range 8 {
		counts[mask&3]++
		mask >>= 2
	}
	err := validateDiscoveredOrder(entries)
	if len(entries) != 8-counts[0] {
		return false
	}
	if len(entries) == 0 {
		return errors.Is(err, errEmptyLineageDirectory)
	}
	seen, gap := false, false
	for _, count := range counts[1:] {
		switch {
		case count == 0:
			gap = seen
		case gap:
			return errors.Is(err, periwinkle.ErrNonContiguousRevision)
		case count > 1:
			return errors.Is(err, periwinkle.ErrDuplicateRevisionVersion)
		default:
			seen = true
		}
	}
	return err == nil && slices.IsSortedFunc(entries, func(a, b discoveredRevision) int { return cmp.Compare(a.version, b.version) })
}

func TestCLILineageOrder(t *testing.T) {
	t.Parallel()
	for mask := range 1 << 16 {
		for _, nearLimit := range []bool{false, true} {
			if !probeCLILineageOrder(uint16(mask), nearLimit) {
				require.Failf(t, "revision order differs", "mask=%x nearLimit=%t", mask, nearLimit)
			}
		}
	}
}

//rocq:generator *lineageOptions generateLineageOptions inputs=all
func generateLineageOptions(mode uint8, revisions, entries int) *lineageOptions {
	names := [...]string{"", "_", "invalid-name", "widgets"}
	return &lineageOptions{packageName: names[int(mode)%len(names)], schemaInputFlags: schemaInputFlags{maxBytes: 128, maxTotalBytes: 256}, maxRevisions: revisions, maxDirectoryEntries: entries}
}

func generateDirectoryHandle(mode uint8, stalled bool) safedisk.FileHandle {
	errorsAtEnd := [...]error{io.EOF, io.ErrUnexpectedEOF, errors.Join(io.EOF, io.ErrClosedPipe)}
	return &lineageReadHandle{entries: []fs.DirEntry{generateLineageEntry(0), generateLineageEntry(1)}, failure: errorsAtEnd[int(mode)%len(errorsAtEnd)], stalled: stalled}
}

func generateLineageEntry(mode uint8) fs.DirEntry {
	names := [...]string{"v1.pwk", "unrelated.txt", "v2.pwk", "v0.pwk"}
	return lineageEntry{filename: names[int(mode)%len(names)]}
}

//rocq:fixture tempdir directory
//rocq:ensures result claim=P-LINEAGE-CONFINEMENT
func probeCLIDirectoryStat(directory string, mode uint8) bool {
	examples := [...]string{"", ".", "missing", "..", "./.", "bad\x00name"}
	name := examples[int(mode)%len(examples)]
	dir, err := statPathConfined(directory, name)
	switch name {
	case ".", "./.":
		return dir && err == nil
	case "", "missing":
		return !dir && err == nil
	default:
		return !dir && err != nil
	}
}

func TestCLIDirectoryStat(t *testing.T) {
	t.Parallel()
	directory := t.TempDir()
	for mode := range uint8(6) {
		require.True(t, probeCLIDirectoryStat(directory, mode), "path mode=%d", mode)
	}
}

func generateUnavailableDirectory(empty bool) string {
	if empty {
		return ""
	}
	return "invalid\x00directory"
}

//rocq:ensures result claim=P-LINEAGE-CAPS,P-LINEAGE-CONFINEMENT
func probeCLILineageCaps(entries, revisions int) bool {
	options := generateLineageOptions(0, revisions, entries)
	if options.validate(generateCommandFlags(true)) != (entries > 0 && revisions > 0) {
		return false
	}
	sandbox := generateReadSandbox(0, []byte("schema"))
	if sandbox == nil {
		return false
	}
	discovered, err := discoverLineageRevisions(context.Background(), sandbox, entries, revisions)
	if sandbox.Close() != nil {
		return false
	}
	switch {
	case revisions <= 0:
		return discovered == nil && errors.Is(err, periwinkle.ErrTooManyRevisions)
	case entries < 2:
		return discovered == nil && errors.Is(err, errTooManyDirectoryEntries)
	case revisions < 2:
		return discovered == nil && errors.Is(err, periwinkle.ErrTooManyRevisions)
	default:
		return err == nil && len(discovered) == 2 && discovered[0].name == "v1.pwk" && discovered[0].version == 1 && discovered[1].name == "v2.pwk" && discovered[1].version == 2
	}
}

func TestCLILineageCaps(t *testing.T) {
	t.Parallel()
	sizes := []int{math.MinInt, -1, 0, 1, 2, 3, math.MaxInt}
	for _, entries := range sizes {
		t.Run(strconv.Itoa(entries), func(t *testing.T) {
			for _, revisions := range sizes {
				require.True(t, probeCLILineageCaps(entries, revisions), "entries=%d revisions=%d", entries, revisions)
			}
		})
	}
}

//rocq:ensures result claim=P-LINEAGE-CAPS
func probeLineageInterrupted(closeCancel, readFailure, closeFailure bool) bool {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	h := &lineageReadHandle{failure: io.EOF, entries: []fs.DirEntry{lineageEntry{filename: "v1.pwk"}}}
	if closeCancel {
		h.onClose = cancel
	} else {
		h.cancel = cancel
	}
	if readFailure {
		h.failure = io.ErrUnexpectedEOF
	}
	if closeFailure {
		h.closeErr = io.ErrClosedPipe
	}
	got, err := readDirectoryBounded(ctx, &lineageReadSandbox{dir: h}, 1)
	return len(got) == 0 && h.closed == 1 && errors.Is(err, context.Canceled) && errors.Is(err, io.ErrUnexpectedEOF) == readFailure && errors.Is(err, io.ErrClosedPipe) == closeFailure
}

func TestCLILineageInterruption(t *testing.T) {
	t.Parallel()
	for bits := range 8 {
		assert.True(t, probeLineageInterrupted(bits&1 != 0, bits&2 != 0, bits&4 != 0), "close-cancel=%t read-error=%t close-error=%t", bits&1 != 0, bits&2 != 0, bits&4 != 0)
	}
	h := &lineageReadHandle{failure: io.ErrUnexpectedEOF, entries: []fs.DirEntry{lineageEntry{filename: "v1.pwk"}, lineageEntry{filename: "v2.pwk"}}}
	got, err := readDirectoryBounded(t.Context(), &lineageReadSandbox{dir: h}, 1)
	assert.Empty(t, got, "entries of an oversized failed page")
	assert.Equal(t, 1, h.closed)
	assert.ErrorIs(t, err, io.ErrUnexpectedEOF)
	assert.ErrorIs(t, err, errTooManyDirectoryEntries)
}

func TestCLILineageInputFailures(t *testing.T) {
	t.Parallel()
	missing := filepath.Join(t.TempDir(), "missing")
	isDirectory, err := statPathDirect(missing)
	assert.NoError(t, err)
	assert.False(t, isDirectory)
	sandbox, err := openLineageSandbox("", "")
	require.ErrorIs(t, err, errNotDirectory)
	require.Nil(t, sandbox)
	valid := writeLineageRevisions(t, testSchemaV0)
	options := lineageOptions{schemaInputFlags: schemaInputFlags{maxBytes: defaultSchemaMaxBytes, maxTotalBytes: defaultSchemaMaxBytes}, maxRevisions: 1, maxDirectoryEntries: 1}
	for _, paths := range [][2]string{{missing, valid}, {valid, missing}} {
		report := &outputReceipt{}
		code := runCompatibilityLineageCompare(t.Context(), paths[0], paths[1], options, report)
		assert.Equal(t, exitFailure, code, "old=%q new=%q", paths[0], paths[1])
		assert.Equal(t, 1, report.calls, "old=%q new=%q", paths[0], paths[1])
	}
}

type refusedLineageSandbox struct {
	safedisk.Sandbox
	err   error
	opens int
}

func (s *refusedLineageSandbox) Open(string) (safedisk.FileHandle, error) {
	s.opens++
	return nil, s.err
}

func TestCLILineageOpenFailures(t *testing.T) {
	t.Parallel()
	got, err := readDirectoryBounded(t.Context(), nil, 1)
	assert.Nil(t, got)
	assert.ErrorIs(t, err, periwinkle.ErrNilRoot)
	ctx, cancel := context.WithCancelCause(t.Context())
	cancel(io.ErrClosedPipe)
	for _, failure := range []error{nil, fs.ErrPermission} {
		sandbox := &refusedLineageSandbox{err: failure}
		got, err := readDirectoryBounded(ctx, sandbox, 1)
		assert.Nil(t, got, "cancelled failure=%v", failure)
		assert.ErrorIs(t, err, io.ErrClosedPipe, "cancelled failure=%v", failure)
		assert.Zero(t, sandbox.opens, "cancelled failure=%v", failure)
		want := failure
		if want == nil {
			want = fs.ErrInvalid
		}
		got, err = readDirectoryBounded(t.Context(), sandbox, 1)
		assert.Nil(t, got, "failure=%v", failure)
		assert.ErrorIs(t, err, want, "failure=%v", failure)
		assert.Equal(t, 1, sandbox.opens, "failure=%v", failure)
	}
}
