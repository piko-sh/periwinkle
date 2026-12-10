module piko.sh/periwinkle/cmd/periwinkle

go 1.27.0

require (
	github.com/stretchr/testify v1.12.1
	go.uber.org/goleak v1.3.0
	piko.sh/periwinkle v0.0.0
	piko.sh/safedisk v0.4.0
)

require go.yaml.in/yaml/v3 v3.0.6 // indirect

replace piko.sh/periwinkle => ../..
