# Copyright 2026 PolitePixels Limited
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#
# This project stands against fascism, authoritarianism, and all forms of
# oppression. We built this to empower people, not to enable those who would
# strip others of their rights and dignity.

.DEFAULT_GOAL := help

GO ?= go
GOLANGCI_LINT ?= golangci-lint
GOMEMLIMIT_UNIT ?= 256MiB
GOMEMLIMIT_BENCH ?= 128MiB
BENCH_COUNT ?= 10
BENCH_TIME ?= 1s
PERIWINKLE_RH ?= ./hack/rocqhopper/bin/periwinkle-rh
ROCQHOPPER_HEAVY ?= bash hack/rocqhopper/heavy.sh
ROCQHOPPER_CONFIG ?= rocqhopper.instruments.yaml
ROCQHOPPER_PORTABLE_CONFIG ?= rocqhopper.portable.yaml
ROCQHOPPER_GOASM_CONFIG ?= hack/rocqhopper/rocqhopper.goasm.yaml
ROCQHOPPER_ZSTD_CONFIG ?= rocqhopper.yaml
ROCQHOPPER_CATALOGUE := hack/rocqhopper/claims.yaml
ROCQHOPPER_REPORTS_DIR ?= .rocqhopper/cache/reports
ROCQHOPPER_FALSIFY_CACHE ?= .rocqhopper/cache/falsify
ROCQHOPPER_PORTABLE_PKGS ?= ./wire/digest ./internal/archtest ./internal/schema ./internal/parser ./internal/compatibility ./internal/codegen .
ROCQHOPPER_PKGS ?= ./wire $(ROCQHOPPER_PORTABLE_PKGS)

.PHONY: help
help: ## Show this help
	@grep -hE '^[a-zA-Z0-9_-]+:.*?## .*$$' $(MAKEFILE_LIST) \
		| awk 'BEGIN {FS = ":.*?## "}; {printf "  \033[36m%-32s\033[0m %s\n", $$1, $$2}'

.PHONY: generate
generate: ## Generate the wire and zstd Plan 9 assembly (.s) files
	GOWORK=off $(GO) -C cmd/asmgen run -mod=readonly . -root "$(CURDIR)"

.PHONY: generate-validate
generate-validate: ## Verify the committed wire and zstd .s files are up to date
	GOWORK=off $(GO) -C cmd/asmgen run -mod=readonly . -root "$(CURDIR)" -validate

.PHONY: build
build: ## Build all packages
	$(GO) build ./...
	$(GO) -C cmd/periwinkle build ./...
	GOWORK=off $(GO) -C zstd build ./...

.PHONY: test
test: ## Run unit tests
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -short ./...
	@cd cmd/periwinkle && GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -short ./...
	@GOWORK=off GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) -C zstd test -short ./...

.PHONY: test-race
test-race: ## Run the default build with the race detector
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -race -count=1 ./...
	@cd cmd/periwinkle && GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -race -count=1 ./...
	@GOWORK=off GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) -C zstd test -race -count=1 ./...

.PHONY: test-safe
test-safe: ## Run the safe build with the race detector
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -race -tags safe -count=1 ./...
	@cd cmd/periwinkle && GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -race -tags safe -count=1 ./...
	@GOWORK=off GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) -C zstd test -race -tags safe -count=1 ./...

.PHONY: test-386
test-386: ## Run tests with 32-bit integers
	@GOARCH=386 GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -count=1 ./...
	@cd cmd/periwinkle && GOARCH=386 GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -count=1 ./...
	@GOWORK=off GOARCH=386 GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) -C zstd test -count=1 ./...

.PHONY: test-wasm
test-wasm: ## Check WebAssembly portability (wasip1/wasm and js/wasm)
	@if command -v wasmtime >/dev/null 2>&1; then \
		GOOS=wasip1 GOARCH=wasm GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -exec wasmtime -count=1 ./... && \
		(cd cmd/periwinkle && GOOS=wasip1 GOARCH=wasm GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -exec wasmtime -count=1 ./...); \
	elif command -v wasmer >/dev/null 2>&1; then \
		GOOS=wasip1 GOARCH=wasm GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -exec wasmer -count=1 ./... && \
		(cd cmd/periwinkle && GOOS=wasip1 GOARCH=wasm GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -exec wasmer -count=1 ./...); \
	else \
		GOOS=wasip1 GOARCH=wasm $(GO) test -c -o /dev/null ./... && \
		(cd cmd/periwinkle && GOOS=wasip1 GOARCH=wasm $(GO) test -c -o /dev/null ./...); \
	fi
	@if command -v node >/dev/null 2>&1; then \
		GOOS=js GOARCH=wasm GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -exec "$$($(GO) env GOROOT)/lib/wasm/go_js_wasm_exec" -count=1 ./wire/...; \
	else \
		GOOS=js GOARCH=wasm $(GO) test -c -o /dev/null ./wire/...; \
	fi
	@GOOS=js GOARCH=wasm $(GO) vet ./...

.PHONY: vet
vet: ## Run go vet (default and -tags safe)
	@$(GO) vet ./...
	@$(GO) vet -tags safe ./...
	@cd cmd/periwinkle && $(GO) vet ./...
	@cd cmd/periwinkle && $(GO) vet -tags safe ./...
	@GOWORK=off $(GO) -C zstd vet ./...
	@GOWORK=off $(GO) -C zstd vet -tags safe ./...
	@GOWORK=off $(GO) -C cmd/asmgen vet ./...
	@GOWORK=off $(GO) -C tests/bench vet ./...
	@GOWORK=off $(GO) -C tests/bench vet -tags safe ./...

.PHONY: lint
lint: ## Run golangci-lint over every module
	$(GOLANGCI_LINT) run --allow-parallel-runners ./...
	cd cmd/periwinkle && $(GOLANGCI_LINT) run --config ../../.golangci.yml --allow-parallel-runners ./...
	cd zstd && GOWORK=off $(GOLANGCI_LINT) run --config ../.golangci.yml --allow-parallel-runners ./...
	cd cmd/asmgen && GOWORK=off $(GOLANGCI_LINT) run --config ../../.golangci.yml --allow-parallel-runners ./...
	cd tests/bench && GOWORK=off $(GOLANGCI_LINT) run --config ../../.golangci.yml --allow-parallel-runners ./...

.PHONY: test-guards
test-guards: ## Check package dependencies, the public API and claim evidence
	@$(GO) test -run '^(TestPackageDAGNoBackEdges|TestRuntimeDependencies|TestGeneratedDependencies|TestExportedFacadeSurfaceGolden|TestClaimsCiteExistingEvidence|TestDirectorySyncBuildSplit)$$' . ./internal/archtest
	@GOWORK=off $(GO) -C zstd test -run '^TestExportedZstdSurfaceGolden$$' .

.PHONY: test-asm
test-asm: generate-validate ## Check both assembly targets and compare native and safe verification
	@GOWORK=off $(GO) -C cmd/asmgen test -mod=readonly -count=1 ./...
	@GOOS=linux GOARCH=amd64 CGO_ENABLED=0 $(GO) vet ./wire
	@GOOS=linux GOARCH=arm64 CGO_ENABLED=0 $(GO) vet ./wire
	@GOWORK=off GOOS=linux GOARCH=amd64 CGO_ENABLED=0 $(GO) -C zstd vet ./...
	@GOWORK=off GOOS=linux GOARCH=arm64 CGO_ENABLED=0 $(GO) -C zstd vet ./...
	@$(GO) test -count=1 -run '^Test(WordMasks|VerifiedRecordPrefix|Vector|ScalarVector|TrustedRootRecord|BlobOffset|VerifyBlobSlab|UTF8)' ./wire
	@$(GO) test -count=1 -tags safe -run '^Test(VerifiedRecordPrefix|ScalarVector|TrustedRootRecord|BlobOffset|VerifyBlobSlab|UTF8)' ./wire
	@GOWORK=off $(GO) -C zstd test -count=1 -run '^Test(Transpose|OffsetColumns|ShouldDeltaColumn|DeltaSIMDParity)' ./...
	@GOWORK=off $(GO) -C zstd test -count=1 -tags safe -run '^Test(Transpose|OffsetColumns|ShouldDeltaColumn|DeltaSIMDParity)' ./...
	@$(GO) test -count=1 -run '^TestGenerated(RecordPrefixTailDiagnostics|ScalarVectors|VectorVerification)$$' ./internal/codegen

.PHONY: test-bench
test-bench: ## Check the benchmark bindings, round trips, allocation limits and charts
	@GOWORK=off $(GO) -C tests/bench test -mod=readonly -count=1 ./...
	@GOWORK=off $(GO) -C tests/bench test -mod=readonly -count=1 -tags safe ./...

.PHONY: fuzz-smoke
fuzz-smoke: ## Fuzz the parser, output paths, digest runtime and inspect verification and check generated schemas
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -fuzz=FuzzParseSchema -fuzztime=10s -parallel=2 ./internal/parser
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -run '^$$' -fuzz '^FuzzGeneratedFilePath$$' -fuzztime=5s -parallel=2 .
	@cd cmd/periwinkle && GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -run '^$$' -fuzz '^FuzzVerifyWireForInspectMatchesWire$$' -fuzztime=5s -parallel=2 .
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -run '^$$' -fuzz '^FuzzDigesterMatchesReferenceEncoder$$' -fuzztime=5s -parallel=2 ./wire/digest
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -run '^$$' -fuzz '^FuzzDigesterStringsAndBytes$$' -fuzztime=5s -parallel=2 ./wire/digest
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) $(GO) test -run TestGeneratedSchemasFreshAndFuzzSmoke ./internal/codegen

.PHONY: bench
bench: ## Run allocation and performance benchmarks
	@GOMEMLIMIT=$(GOMEMLIMIT_BENCH) $(GO) test -bench . -benchmem -run '^$$' ./...

.PHONY: bench-consumer
bench-consumer: ## Sample wire, generated runtime and generator costs separately
	@set -eu; \
	directory="$$(mktemp -d)"; \
	trap 'rm -rf -- "$$directory"' EXIT; \
	export GOMEMLIMIT=$(GOMEMLIMIT_BENCH) GOWORK=off; \
	export PWK_BENCH_EXPORT_DIR="$$directory/runtime" PWK_LINEAGE_BENCH_EXPORT_DIR="$$directory/lineage"; \
	$(GO) test -mod=readonly -count=1 -run '^(TestGeneratedBenchHarness|TestGenerateLineageBenchmarkHarness)$$' ./internal/codegen; \
	benchmark() { \
		$(GO) test -mod=readonly -benchmem -run '^$$' -bench "$$1" -benchtime="$(BENCH_TIME)" -count="$(BENCH_COUNT)" -cpu=1 -p=1 "$$2"; \
	}; \
	benchmark '^(BenchmarkOpenHeader|BenchmarkOpenSection|BenchmarkVerifyStringSlab)$$/^(Compatible|10Sections_NoCRC|UTF8_4096)$$' ./wire; \
	(cd "$$PWK_BENCH_EXPORT_DIR" && benchmark '^(BenchmarkEncode|BenchmarkVerify|BenchmarkPartialDecode|BenchmarkReadWalkLookup)$$/^(Bytecode_Warm|Telemetry_Warm|TemplateAST_Builder_Warm|Bytecode_Compatible|Bytecode_Strict|Bytecode_OpenFull|SearchIndex_FindTerms_Hit|Telemetry_WalkFieldPinned)$$' ./benchsuite && benchmark '^BenchmarkFullDecode$$/^(Telemetry|TemplateAST|TypeData)(_DecodeInto_Pinned)?$$' ./benchsuite); \
	(cd "$$PWK_LINEAGE_BENCH_EXPORT_DIR" && benchmark '^BenchmarkPWK1(LatestOpenWithUpcaster|V1ToV2UpcastDecode|InspectJSON)$$' ./chargeorder_pwk); \
	benchmark '^BenchmarkCodegenGenerate$$/^(bytecode|template_ast)\.pwk$$' ./internal/codegen

.PHONY: coverage
coverage: ## Print per-package and total statement coverage
	@set -eu; \
	directory="$$(mktemp -d)"; \
	trap 'rm -rf -- "$$directory"' EXIT; \
	export GOMEMLIMIT=$(GOMEMLIMIT_UNIT); \
	for module in . cmd/periwinkle zstd; do \
		$(GO) -C "$$module" test -coverprofile="$$directory/coverage.out" ./...; \
		$(GO) -C "$$module" tool cover -func="$$directory/coverage.out" > "$$directory/summary"; \
		tail -n 1 "$$directory/summary"; \
	done

.PHONY: build-periwinkle-rh
build-periwinkle-rh: ## Build the custom periwinkle-rh RocqHopper binary
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) bash hack/rocqhopper/build-periwinkle-rh.sh

.PHONY: test-rh
test-rh: ## Vet, test and lint cmd/periwinkle-rh against a local RocqHopper checkout
	@GOMEMLIMIT=$(GOMEMLIMIT_UNIT) bash hack/rocqhopper/build-periwinkle-rh.sh --vet --test --lint --no-publish

.PHONY: test-rocqhopper-instruments
test-rocqhopper-instruments: ## Verify RocqHopper facts, premises, models, and inventory
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) record-facts --check
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) premise periwinkle.wire-layout
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) premise periwinkle.schema-corpus
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) premise periwinkle.dependency-closure
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) premise periwinkle.lineage-oracle
	@(cd cmd/periwinkle && bash "../../hack/rocqhopper/heavy.sh" "$(abspath $(PERIWINKLE_RH))" models check -c "../../rocqhopper.yaml" .)
	@(cd zstd && GOWORK=off bash "../hack/rocqhopper/heavy.sh" "$(abspath $(PERIWINKLE_RH))" models check -c "../rocqhopper.yaml" .)
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) inventory

.PHONY: test-rocqhopper-goasm
test-rocqhopper-goasm: ## Check Go assembly contracts and static invariants on amd64 and arm64
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) check -c $(ROCQHOPPER_GOASM_CONFIG) --claims ./wire
	@(cd zstd && GOWORK=off bash "../hack/rocqhopper/heavy.sh" "$(abspath $(PERIWINKLE_RH))" check -c "../$(ROCQHOPPER_GOASM_CONFIG)" --claims .)

.PHONY: test-rocqhopper
.NOTPARALLEL: test-rocqhopper
test-rocqhopper: test-rocqhopper-instruments test-rocqhopper-goasm test-rocqhopper-generated ## Check source and generated packages and join their reports
	@echo "=== periwinkle-rh prove --lint ==="
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) prove --lint -c $(ROCQHOPPER_CONFIG) $(ROCQHOPPER_PKGS)
	@(cd zstd && GOWORK=off bash "../hack/rocqhopper/heavy.sh" "$(abspath $(PERIWINKLE_RH))" prove --lint -c "../$(ROCQHOPPER_ZSTD_CONFIG)" .)
	@echo "=== periwinkle-rh prove-theories ==="
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) prove-theories -Q rocq/proofs/lib=Proofs.lib -Q rocq/proofs/spec=Proofs.spec \
		rocq/proofs/lib/AlignOpt.v \
		rocq/proofs/lib/GraphVerify.v \
		rocq/proofs/lib/CompatModel.v \
		rocq/proofs/lib/PWKD1.v \
		rocq/proofs/lib/PWKD1Vectors.v \
		rocq/proofs/lib/BlobOffsetsProof.v \
		rocq/proofs/lib/WordMasksProof.v \
		rocq/proofs/lib/UTF8TablesProof.v \
		rocq/proofs/spec/PwkSchema.v \
		rocq/proofs/spec/WireFrame.v \
		rocq/proofs/spec/DescriptorTables.v
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) prove-theories -Q zstd/rocq/proofs/lib=ZstdProofs.lib \
		zstd/rocq/proofs/lib/TileTranspose.v \
		zstd/rocq/proofs/lib/ZstdAlgebra.v \
		zstd/rocq/proofs/lib/DeltaProof.v \
		zstd/rocq/proofs/lib/TransposeProof.v
	@set -e; \
	root="$$(pwd)"; \
	falsify_cache="$(abspath $(ROCQHOPPER_FALSIFY_CACHE))"; \
	mkdir -p "$(ROCQHOPPER_REPORTS_DIR)" "$$falsify_cache"; \
	reports="$(ROCQHOPPER_REPORTS_DIR)/generated_corpus.json"; \
	wire_report="$(ROCQHOPPER_REPORTS_DIR)/wire.json"; \
	echo "=== periwinkle-rh check ./wire ==="; \
	$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) check -c $(ROCQHOPPER_CONFIG) --falsify-cache "$$falsify_cache" --format json --claims --tests --prove=auto --certify ./wire > "$$wire_report"; \
	reports="$$reports,$$wire_report"; \
	portable_report="$(ROCQHOPPER_REPORTS_DIR)/portable.json"; \
	echo "=== periwinkle-rh check portable packages ==="; \
	$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) check -c $(ROCQHOPPER_PORTABLE_CONFIG) --falsify-cache "$$falsify_cache" --format json --claims --tests --prove=auto --certify $(ROCQHOPPER_PORTABLE_PKGS) > "$$portable_report"; \
	reports="$$reports,$$portable_report"; \
	cmd_report="$(abspath $(ROCQHOPPER_REPORTS_DIR))/cmd_periwinkle.json"; \
	echo "=== periwinkle-rh check ./cmd/periwinkle ==="; \
	(cd cmd/periwinkle && PERIWINKLE_RH_FACTS="$$root/hack/rocqhopper/facts" bash "$$root/hack/rocqhopper/heavy.sh" "$(abspath $(PERIWINKLE_RH))" check -c "$$root/$(ROCQHOPPER_PORTABLE_CONFIG)" --falsify-cache "$$falsify_cache" --format json --claims --tests --prove=auto --certify . > "$$cmd_report"); \
	reports="$$reports,$$cmd_report"; \
	zstd_report="$(abspath $(ROCQHOPPER_REPORTS_DIR))/zstd.json"; \
	echo "=== periwinkle-rh check ./zstd ==="; \
	(cd zstd && GOWORK=off PERIWINKLE_RH_FACTS="$$root/hack/rocqhopper/facts" bash "$$root/hack/rocqhopper/heavy.sh" "$(abspath $(PERIWINKLE_RH))" check -c "$$root/$(ROCQHOPPER_ZSTD_CONFIG)" --falsify-cache "$$falsify_cache" --format json --claims --tests --prove=auto --certify . > "$$zstd_report"); \
	reports="$$reports,$$zstd_report"; \
	echo "=== periwinkle-rh claims --catalogue ==="; \
	$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) claims --report "$$reports" --catalogue "$(ROCQHOPPER_CATALOGUE)" --all; \
	echo "=== periwinkle-rh coverage --by claim ==="; \
	$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) coverage --report "$$reports" --catalogue "$(ROCQHOPPER_CATALOGUE)" --by claim

.PHONY: test-rocqhopper-fast
test-rocqhopper-fast: ## Fast incremental RocqHopper check reusing caches and receipts
	@set -e; \
	falsify_cache="$(abspath $(ROCQHOPPER_FALSIFY_CACHE))"; \
	mkdir -p "$$falsify_cache"; \
	$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) check -c $(ROCQHOPPER_PORTABLE_CONFIG) --falsify-cache "$$falsify_cache" --affected-since origin/master --claims --tests --prove=auto ./wire $(ROCQHOPPER_PORTABLE_PKGS)

.PHONY: test-rocqhopper-generated-fast
test-rocqhopper-generated-fast: ## Check generated packages without a prover
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) check-generated --stable-stage --batch --falsify-cache "$(abspath $(ROCQHOPPER_FALSIFY_CACHE))"

.PHONY: test-rocqhopper-generated
test-rocqhopper-generated: ## Run certified RocqHopper checks on staged generated corpus and lineage fixtures
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) premise periwinkle.generated-code
	@$(ROCQHOPPER_HEAVY) $(PERIWINKLE_RH) check-generated --certify --stable-stage --batch --falsify-cache "$(abspath $(ROCQHOPPER_FALSIFY_CACHE))" --reports-dir "$(ROCQHOPPER_REPORTS_DIR)"

.PHONY: fmt
fmt: ## Format the source tree
	$(GO) fmt ./...
	$(GO) -C cmd/periwinkle fmt ./...
	GOWORK=off $(GO) -C zstd fmt ./...
	GOWORK=off $(GO) -C cmd/asmgen fmt ./...
	GOWORK=off $(GO) -C tests/bench fmt ./...

.PHONY: fmt-check
fmt-check: ## Fail when any file needs gofmt
	@files=$$(git ls-files -z '*.go' | xargs -0 gofmt -l); if [ -n "$$files" ]; then echo "gofmt needs to be run on:"; echo "$$files"; exit 1; fi

.PHONY: tidy
tidy: ## Tidy the module dependencies
	$(GO) mod tidy
	$(GO) -C cmd/periwinkle mod tidy
	GOWORK=off $(GO) -C zstd mod tidy
	GOWORK=off $(GO) -C cmd/asmgen mod tidy
	GOWORK=off $(GO) -C tests/bench mod tidy

.PHONY: tidy-check
tidy-check: ## Fail when go.mod or go.sum is not tidy
	$(GO) mod tidy -diff
	$(GO) -C cmd/periwinkle mod tidy -diff
	GOWORK=off $(GO) -C zstd mod tidy -diff
	GOWORK=off $(GO) -C cmd/asmgen mod tidy -diff
	GOWORK=off $(GO) -C tests/bench mod tidy -diff

.PHONY: check
check: fmt-check tidy-check vet lint test-guards test-asm test-race test-safe test-386 test-wasm test-bench fuzz-smoke ## Run pull request checks
