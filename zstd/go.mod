module piko.sh/periwinkle/zstd

go 1.27.0

require (
	github.com/klauspost/compress v1.20.4
	github.com/stretchr/testify v1.12.1
	go.uber.org/goleak v1.3.0
	go.yaml.in/yaml/v3 v3.0.6
	piko.sh/periwinkle v0.0.0-20261214034403-f67b906184c0
)

replace piko.sh/periwinkle => ..
