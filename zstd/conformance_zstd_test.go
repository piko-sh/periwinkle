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

package zstd

import (
	"bytes"
	"errors"

	"piko.sh/periwinkle/wire"
)

func classifyZSTDErr(err error) string {
	switch {
	case err == nil:
		return ""
	case errors.Is(err, ErrClosed):
		return "ErrClosed"
	case errors.Is(err, wire.ErrInvalidMagic):
		return "ErrInvalidMagic"
	case errors.Is(err, wire.ErrLimitExceeded):
		return "ErrLimitExceeded"
	case errors.Is(err, ErrCorrupt):
		return "ErrCorrupt"
	case errors.Is(err, wire.ErrTruncated):
		return "ErrTruncated"
	default:
		return err.Error()
	}
}

//rocq:conforms ZSTD flow=codecFrame draws=0
func conformZSTDCodecFrame(readerShuffled bool, sendPWS1 bool, closeFirst bool, tightLimit bool) (accepted bool, errClass string, matched bool) {
	frame, ok := buildProbeMultiSectionFrame(0x42, false)
	if !ok {
		return false, "build", false
	}
	writerLimits := wire.DefaultVerifyLimits(wire.WithMaxBytes(uint64(len(frame))), wire.WithVerifyChecksum(true))
	var (
		writer *Codec
		err    error
	)
	if sendPWS1 {
		writer, err = NewShuffled(&writerLimits)
	} else {
		writer, err = New(&writerLimits)
	}
	if err != nil {
		return false, classifyZSTDErr(err), false
	}
	compressed, err := writer.Compress(nil, frame)
	_ = writer.Close()
	if err != nil {
		return false, classifyZSTDErr(err), false
	}

	readerLimits := writerLimits
	if tightLimit {
		readerLimits = wire.DefaultVerifyLimits(wire.WithMaxBytes(wire.HeaderSize))
	}
	var reader *Codec
	if readerShuffled {
		reader, err = NewShuffled(&readerLimits)
	} else {
		reader, err = New(&readerLimits)
	}
	if err != nil {
		return false, classifyZSTDErr(err), false
	}
	if closeFirst {
		_ = reader.Close()
	} else {
		defer func() { _ = reader.Close() }()
	}
	restored, err := reader.Decompress(nil, compressed)
	if err != nil {
		return false, classifyZSTDErr(err), false
	}
	return true, "", bytes.Equal(restored, frame)
}
