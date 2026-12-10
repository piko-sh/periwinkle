module piko.sh/periwinkle/tests/bench

go 1.27.0

require (
	capnproto.org/go/capnp/v3 v3.1.0-alpha.2
	github.com/google/flatbuffers v25.2.10+incompatible
	github.com/klauspost/compress v1.20.4
	github.com/stretchr/testify v1.12.1
	go.uber.org/goleak v1.3.0
	google.golang.org/protobuf v1.36.6
	piko.sh/periwinkle v0.0.0
	piko.sh/periwinkle/zstd v0.0.0
)

require (
	github.com/colega/zeropool v0.0.0-20230505084239-6fb4a4f75381 // indirect
	go.yaml.in/yaml/v3 v3.0.6 // indirect
	golang.org/x/sync v0.7.0 // indirect
)

replace (
	piko.sh/periwinkle => ../..
	piko.sh/periwinkle/zstd => ../../zstd
)

tool (
	capnproto.org/go/capnp/v3/capnpc-go
	google.golang.org/protobuf/cmd/protoc-gen-go
)
