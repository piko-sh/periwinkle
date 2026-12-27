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
	"errors"
	"flag"
	"fmt"
	"math"
)

const (
	// defaultSchemaMaxBytes limits the size of each schema unless overridden.
	defaultSchemaMaxBytes int64 = 16 << 20

	// flagRootDescription describes the shared file confinement option.
	flagRootDescription = "confine input and output files to this directory"

	// flagMaxTotalBytes identifies an explicit batch limit.
	flagMaxTotalBytes = "max-total-bytes"
)

// schemaInputFlags holds the input limits shared by schema commands.
type schemaInputFlags struct {
	// rootDirectory confines file access when specified.
	rootDirectory string

	// maxBytes limits each input file in bytes.
	maxBytes int64

	// maxTotalBytes caps the combined input size in bytes.
	maxTotalBytes int64
}

// registerInputs registers the file confinement and byte limits for schema commands.
//
// Takes flagSet (*flag.FlagSet) which receives the input flags.
//
//rocq:requires self != nil && flagSet != nil claim=P-CLI-EXIT
func (f *schemaInputFlags) registerInputs(flagSet *flag.FlagSet) {
	flagSet.StringVar(&f.rootDirectory, "root", "", flagRootDescription)
	flagSet.Int64Var(&f.maxBytes, "max-bytes", defaultSchemaMaxBytes, "maximum bytes per schema")
	flagSet.Int64Var(&f.maxTotalBytes, flagMaxTotalBytes, 0, fmt.Sprintf(
		"maximum bytes per batch or lineage (default %d or --max-bytes, whichever is larger)",
		defaultSchemaMaxBytes,
	))
}

// validateFileLimit requires space for one extra byte to detect oversized input.
//
// Takes flagSet (*flag.FlagSet) which supplies the command name and diagnostic output.
//
// Returns bool which reports whether the file limit is usable.
//
//rocq:requires self != nil && flagSet != nil claim=P-CLI-EXIT
//rocq:ensures result == (0 < self.maxBytes && self.maxBytes < math.MaxInt) claim=P-CLI-EXIT
func (f *schemaInputFlags) validateFileLimit(flagSet *flag.FlagSet) bool {
	if f.maxBytes <= 0 || f.maxBytes >= math.MaxInt {
		fmt.Fprintf(flagSet.Output(), "periwinkle %s: --max-bytes must be between 1 and %d\n", flagSet.Name(), math.MaxInt-1)
		return false
	}
	return true
}

// validateTotalLimit applies the default batch limit only when the flag was omitted.
//
// Takes flagSet (*flag.FlagSet) which holds the parsed command flags.
//
// Returns bool which reports whether the total byte limit is positive.
//
//rocq:requires self != nil && flagSet != nil claim=P-CLI-EXIT
//rocq:ensures result == (self.maxTotalBytes > 0) claim=P-CLI-EXIT
//rocq:ensures old(self.maxTotalBytes) != 0 ==> self.maxTotalBytes == old(self.maxTotalBytes) claim=P-CLI-EXIT
func (f *schemaInputFlags) validateTotalLimit(flagSet *flag.FlagSet) bool {
	if f.maxTotalBytes == 0 {
		explicit := false
		flagSet.Visit(func(visited *flag.Flag) {
			if visited.Name == flagMaxTotalBytes {
				explicit = true
			}
		})
		if !explicit {
			f.maxTotalBytes = max(defaultSchemaMaxBytes, f.maxBytes)
		}
	}
	if f.maxTotalBytes <= 0 {
		fmt.Fprintf(flagSet.Output(), "periwinkle %s: --max-total-bytes must be positive\n", flagSet.Name())
		return false
	}
	return true
}

// parseCommandFlags parses subcommand flags and handles help requests.
//
// Takes flagSet (*flag.FlagSet) which holds the command flags.
// Takes arguments ([]string) which lists the command arguments.
//
// Returns int which is exitSuccess for valid flags or help, and exitUsage otherwise.
// Returns bool which reports whether the command should run.
//
//rocq:requires flagSet != nil claim=P-CLI-EXIT
//rocq:ensures result.0 == exitSuccess || result.0 == exitUsage claim=P-CLI-EXIT
//rocq:ensures result.1 ==> result.0 == exitSuccess claim=P-CLI-EXIT
func parseCommandFlags(flagSet *flag.FlagSet, arguments []string) (int, bool) {
	err := flagSet.Parse(arguments)
	switch {
	case err == nil:
		return exitSuccess, true
	case errors.Is(err, flag.ErrHelp):
		return exitSuccess, false
	default:
		return exitUsage, false
	}
}
