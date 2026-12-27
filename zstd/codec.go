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
	"fmt"
	"math"
	"slices"

	"github.com/klauspost/compress/zstd"
	"piko.sh/periwinkle/wire"
)

const (
	// DefaultMaxRetainedScratch is the scratch capacity in bytes a codec keeps between calls
	// unless WithMaxRetainedScratch selects another threshold.
	DefaultMaxRetainedScratch = 8 << 20

	// maxWindow bounds Zstandard history independently of the decoded frame size.
	maxWindow = 8 << 20

	// maxDecoderMemory limits the streaming decoder window and the declared size of
	// single-segment frames.
	//
	// MaxBytes separately caps the total decoded output.
	maxDecoderMemory = maxWindow

	// overheadInterval allows one byte of overhead per group of input bytes.
	overheadInterval = 128

	// framingAllowance provides space for headers on small messages.
	framingAllowance = 1024

	// pws1OverheadShift reserves one byte per 16 frame bytes for tags and masks.
	pws1OverheadShift = 4

	// maxEncoderOptions sets the preallocated capacity for Zstandard writer options.
	maxEncoderOptions = 4

	// maxDecoderOptions sets the preallocated capacity for Zstandard reader options.
	maxDecoderOptions = 6
)

// EncoderLevel selects a Zstandard compression speed and ratio trade-off.
type EncoderLevel uint8

const (
	// LevelDefault selects balanced Zstandard compression speed and ratio.
	LevelDefault EncoderLevel = iota

	// LevelFastest selects the fastest Zstandard compression level.
	LevelFastest

	// LevelBetter selects higher Zstandard compression at extra CPU cost.
	LevelBetter

	// LevelBest selects the strongest Zstandard compression setting.
	LevelBest
)

var (
	// ErrClosed reports use of a closed or uninitialised codec.
	ErrClosed = errors.New("zstd: codec is closed")

	// ErrInvalidLevel reports an unrecognised Zstandard encoder level option.
	ErrInvalidLevel = errors.New("zstd: invalid encoder level")

	// ErrCorrupt identifies a rejected Zstandard stream and accompanies the underlying
	// decoder error.
	ErrCorrupt = errors.New("zstd: corrupt Zstandard stream")
)

// Option configures a new codec.
type Option func(*codecConfig)

// Codec compresses and decompresses one PWK1 frame at a time.
//
// Create a codec with New or NewShuffled and reuse it across messages. Do not copy a
// codec or use it concurrently. Results belong to the caller and survive Close.
type Codec struct {
	// encoder writes independent Zstandard frames.
	encoder *zstd.Encoder

	// decoder streams blocks into the bounded output.
	decoder *zstd.Decoder

	// scratch holds a shuffled frame during compression or decompression.
	scratch []byte

	// output appends decoded blocks to the bounded target buffer.
	output frameWriter

	// input supplies the current compressed stream.
	input bytes.Reader

	// limits controls the PWK1 header, directory and checksum checks.
	limits wire.VerifyLimits

	// maxRetainedScratch caps the scratch capacity kept after each call.
	maxRetainedScratch int

	// shuffled enables the PWS1 layout for eligible tables and slabs.
	shuffled bool
}

// New creates a codec for PWK1 frames in Zstandard streams.
//
// MaxBytes limits the decoded frame size. Zero selects 64 MiB and larger limits are
// capped at wire.MaxWireBytesV1. The Zstandard window is limited to 8 MiB. Call Close to
// release codec buffers.
//
// New applies non-nil options in order. The last setting for each option wins.
//
// Takes limits (*wire.VerifyLimits) which sets the frame policy or selects
// wire.DefaultVerifyLimits when nil.
// Takes options (...Option) which set the compression level or raw dictionary.
//
// Returns *Codec which is ready to use on success.
// Returns error which reports an invalid option or initialisation failure.
//
//rocq:owns result.0
func New(limits *wire.VerifyLimits, options ...Option) (*Codec, error) {
	var resolved wire.VerifyLimits
	resolved = *wire.ResolveVerifyLimits(limits, &resolved)
	resolved.Scratch = nil
	var config codecConfig
	for _, option := range options {
		if option != nil {
			option(&config)
		}
	}
	zstdLevel, err := zstdEncoderLevel(config.level)
	if err != nil {
		return nil, err
	}
	encoderOptions := make([]zstd.EOption, 0, maxEncoderOptions)
	encoderOptions = append(
		encoderOptions,
		zstd.WithEncoderConcurrency(1),
		zstd.WithWindowSize(maxWindow),
		zstd.WithEncoderLevel(zstdLevel),
	)
	decoderOptions := make([]zstd.DOption, 0, maxDecoderOptions)
	decoderOptions = append(
		decoderOptions,
		zstd.WithDecoderConcurrency(1),
		zstd.WithDecoderLowmem(true),
		zstd.WithDecoderMaxMemory(maxDecoderMemory),
		zstd.WithDecoderMaxWindow(maxWindow),
		zstd.WithDecodeBuffersBelow(0),
	)
	if len(config.dictionary) > 0 {
		encoderOptions = append(encoderOptions, zstd.WithEncoderDictRaw(0, config.dictionary))
		decoderOptions = append(decoderOptions, zstd.WithDecoderDictRaw(0, config.dictionary))
	}
	encoder, err := zstd.NewWriter(nil, encoderOptions...)
	if err != nil {
		return nil, err
	}
	decoder, err := zstd.NewReader(nil, decoderOptions...)
	if err != nil {
		return nil, errors.Join(err, encoder.Close())
	}
	maxRetainedScratch := config.maxRetainedScratch
	if maxRetainedScratch <= 0 {
		maxRetainedScratch = DefaultMaxRetainedScratch
	}
	return &Codec{
		encoder: encoder, decoder: decoder, scratch: nil, output: frameWriter{},
		input: bytes.Reader{}, limits: resolved, maxRetainedScratch: maxRetainedScratch, shuffled: false,
	}, nil
}

// NewShuffled creates a codec that transforms eligible PWK1 sections before compression.
//
// Use this mode only when both peers support PWS1. The codec reads plain PWK1 and
// shuffled PWS1 messages. A codec created by New rejects PWS1. Call Close to release the
// codec buffers.
//
// Takes limits (*wire.VerifyLimits) which sets the same limits as New, or nil.
// Takes options (...Option) which configure the codec as in New.
//
// Returns *Codec which is ready to use on success.
// Returns error which reports an invalid option or initialisation failure.
//
//rocq:owns result.0
func NewShuffled(limits *wire.VerifyLimits, options ...Option) (*Codec, error) {
	codec, err := New(limits, options...)
	if err != nil {
		return nil, err
	}
	codec.shuffled = true
	return codec, nil
}

// MaxCompressedSize reports the compressed input limit in bytes.
//
// Use this limit before reading a complete message. A shuffled codec adds a PWS1
// allowance of one byte per 16 frame bytes. Zstandard framing adds 1 KiB plus one byte
// per 128 bytes of the resulting limit.
//
// Returns int which gives the limit capped at math.MaxInt.
//
//rocq:requires self != nil claim=P-ZSTD-FRAMING
//rocq:ensures result >= 0 claim=P-ZSTD-FRAMING
func (c *Codec) MaxCompressedSize() int {
	return maxCompressedSizeCore(c.limits.MaxBytes, c.shuffled)
}

// Compress checks the PWK1 header and checksum policy and appends a Zstandard frame.
//
// The destination must not overlap the input. Compress does not check the schema.
//
// A shuffled codec checks the directory and writes PWS1 if any section qualifies. Slabs,
// record tables and fixed vectors need at least eight entries. Tables and vectors also
// need a stride of 2 to 512 bytes. Other frames keep their PWK1 layout.
//
// Takes destination ([]byte) which supplies the prefix and optional spare capacity.
// Takes frame ([]byte) which contains one uncompressed PWK1 frame.
//
// Returns []byte which holds the prefix and compressed frame, or nil on failure.
// Returns error which reports ErrClosed, a frame error or a size limit violation.
func (c *Codec) Compress(destination, frame []byte) ([]byte, error) {
	if c.encoder == nil {
		return nil, ErrClosed
	}
	payload := frame
	if c.shuffled {
		var err error
		payload, err = c.shuffle(frame)
		if err != nil {
			c.releaseScratch()
			return nil, err
		}
	} else {
		var header wire.Header
		if err := wire.OpenHeaderAndVerifyChecksumInto(frame, &c.limits, &header); err != nil {
			return nil, err
		}
	}
	if compressedBound(uint64(len(payload))) > math.MaxInt-uint64(len(destination)) {
		c.releaseScratch()
		return nil, wire.ErrLimitExceeded
	}
	result := c.encoder.EncodeAll(payload, destination)
	c.releaseScratch()
	return result, nil
}

// Decompress appends one PWK1 frame and checks its header and checksum policy.
//
// MaxBytes limits the decoded frame across all blocks. A shuffled codec allows extra PWS1
// framing bytes, but the restored frame must still fit MaxBytes. If a block exceeds its
// budget and fails its Zstandard checksum, wire.ErrLimitExceeded takes precedence.
//
// For PWS1, the codec checks the directory before restoration and verifies any requested
// CRC32C against the restored PWK1 bytes. Use the generated opener to verify the schema
// and record contents before reading.
//
// The destination must not overlap the input. A failure can overwrite spare capacity
// beyond the original prefix.
//
// Takes destination ([]byte) which supplies the prefix and optional spare capacity.
// Takes compressed ([]byte) which holds the complete Zstandard stream.
//
// Returns []byte which holds the prefix and decoded frame, or nil on failure.
// Returns error which reports ErrClosed, a size limit violation, a decompression error or
// a failed header, directory or checksum check.
func (c *Codec) Decompress(destination, compressed []byte) ([]byte, error) {
	if c.decoder == nil {
		return nil, ErrClosed
	}
	if len(compressed) > c.MaxCompressedSize() {
		return nil, wire.ErrLimitExceeded
	}
	if c.shuffled {
		result, err := c.decompressShuffled(destination, compressed)
		c.releaseScratch()
		return result, err
	}
	return c.decompressPlain(destination, compressed)
}

// Close releases the codec buffers and prevents further compression or decompression.
//
// Returns error which reports an encoder shutdown failure or nil if already closed.
//
//rocq:releases self claim=P-ZSTD-LIFECYCLE
func (c *Codec) Close() error {
	if c.encoder == nil {
		return nil
	}
	c.decoder.Close()
	err := c.encoder.Close()
	c.encoder, c.decoder = nil, nil
	c.scratch = nil
	return err
}

// releaseScratch drops the scratch buffer when its capacity exceeds the retention limit.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-ZSTD-LIFECYCLE,P-ZSTD-SCRATCH
//rocq:nopanic claim=P-ZSTD-LIFECYCLE,P-ZSTD-SCRATCH
//rocq:ensures self.maxRetainedScratch >= 0 ==> cap(self.scratch) <= self.maxRetainedScratch claim=P-ZSTD-SCRATCH
func (c *Codec) releaseScratch() {
	if cap(c.scratch) > c.maxRetainedScratch {
		c.scratch = nil
	}
}

// decompressPlain decodes directly into destination and checks the PWK1 header and
// checksum policy.
//
// Takes destination ([]byte) which supplies the prefix and optional spare capacity.
// Takes compressed ([]byte) which holds the complete Zstandard stream.
//
// Returns []byte which holds the prefix and PWK1 frame, or nil on failure.
// Returns error which reports a limit, decompression, header or checksum failure.
func (c *Codec) decompressPlain(destination, compressed []byte) ([]byte, error) {
	result, err := c.decodePlainStream(destination, compressed)
	if err != nil {
		return nil, err
	}
	frame := result[len(destination):]
	if len(frame) >= len(frameMagic) && string(frame[:len(frameMagic)]) != frameMagic {
		return nil, wire.ErrInvalidMagic
	}
	var header wire.Header
	if err := wire.OpenHeaderAndVerifyChecksumInto(frame, &c.limits, &header); err != nil {
		return nil, err
	}
	return result, nil
}

// decompressShuffled restores PWS1 messages and accepts plain PWK1 frames.
//
// Takes destination ([]byte) which supplies the prefix and optional spare capacity.
// Takes compressed ([]byte) which holds the complete Zstandard stream.
//
// Returns []byte which holds the prefix and PWK1 frame, or nil on failure.
// Returns error which reports a limit, decompression, header, directory or checksum
// failure.
func (c *Codec) decompressShuffled(destination, compressed []byte) ([]byte, error) {
	prefixLen := len(destination)
	result, switched, err := c.decodeShuffledStream(destination, compressed)
	if switched {
		c.scratch = result
	}
	if err != nil {
		return nil, err
	}
	if switched {
		return c.restore(destination, result)
	}
	frame := result[prefixLen:]
	if len(frame) >= len(frameMagic) && string(frame[:len(frameMagic)]) != frameMagic {
		return nil, wire.ErrInvalidMagic
	}
	var header wire.Header
	if err := wire.OpenHeaderAndVerifyChecksumInto(frame, &c.limits, &header); err != nil {
		return nil, err
	}
	return result, nil
}

// decodeShuffledStream decodes PWK1 bytes into destination and PWS1 bytes into scratch.
//
// Takes destination ([]byte) which supplies the prefix and optional spare capacity.
// Takes compressed ([]byte) which holds the complete Zstandard stream.
//
// Returns []byte which holds the prefix and PWK1 bytes, or the PWS1 bytes alone. It can
// be partial on failure.
// Returns bool which is true when the result uses the codec's scratch storage.
// Returns error which reports a limit violation or Zstandard decoder failure.
func (c *Codec) decodeShuffledStream(destination, compressed []byte) ([]byte, bool, error) {
	maxShuffled := min(c.limits.MaxBytes, math.MaxInt)
	extra := min(pws1Overhead(c.limits.MaxBytes), math.MaxInt-maxShuffled)
	return c.decodeStream(compressed, frameWriter{
		data:            destination,
		scratch:         c.scratch[:0],
		prefixLen:       len(destination),
		remaining:       min(c.limits.MaxBytes, math.MaxInt-uint64(len(destination))),
		shuffledBudget:  maxShuffled + extra,
		allowShuffled:   true,
		switchedScratch: false,
		exceeded:        false,
	})
}

// decodePlainStream decodes a stream into destination without looking for PWS1.
//
// Takes destination ([]byte) which supplies the prefix and optional spare capacity.
// Takes compressed ([]byte) which holds the complete Zstandard stream.
//
// Returns []byte which holds the prefix and decoded bytes, including partial output on
// failure.
// Returns error which reports a limit violation or Zstandard decoder failure.
func (c *Codec) decodePlainStream(destination, compressed []byte) ([]byte, error) {
	result, _, err := c.decodeStream(compressed, frameWriter{
		data:            destination,
		scratch:         nil,
		prefixLen:       len(destination),
		remaining:       min(c.limits.MaxBytes, math.MaxInt-uint64(len(destination))),
		shuffledBudget:  0,
		allowShuffled:   false,
		switchedScratch: false,
		exceeded:        false,
	})
	return result, err
}

// decodeStream sends every decoded Zstandard block to output.
//
// Takes compressed ([]byte) which holds the complete Zstandard stream.
// Takes output (frameWriter) which holds the target buffers and size limits.
//
// Returns []byte which holds the decoded bytes, including partial output on failure.
// Returns bool which is true when the bytes went to the scratch storage of output.
// Returns error which reports a limit violation or Zstandard decoder failure.
func (c *Codec) decodeStream(compressed []byte, output frameWriter) ([]byte, bool, error) {
	c.input.Reset(compressed)
	defer c.input.Reset(nil)
	if err := c.decoder.Reset(&c.input); err != nil {
		return output.data, false, decoderError(err)
	}
	c.output = output
	_, err := c.decoder.WriteTo(&c.output)
	result, switched := c.output.data, c.output.switchedScratch
	switch {
	case c.output.exceeded:
		err = wire.ErrLimitExceeded
	case err != nil:
		err = decoderError(err)
	}
	c.output = frameWriter{}
	return result, switched, err
}

// codecConfig stores the chosen compression level and dictionary.
type codecConfig struct {
	// dictionary stores an owned copy of an optional raw Zstandard dictionary.
	dictionary []byte

	// maxRetainedScratch caps retained capacity in bytes, with non-positive values selecting
	// DefaultMaxRetainedScratch.
	maxRetainedScratch int

	// level selects the Zstandard encoder compression level.
	level EncoderLevel
}

// frameWriter limits the combined output of all blocks in a compressed stream.
type frameWriter struct {
	// data holds the prefix and the bytes decoded so far.
	data []byte

	// scratch supplies fallback scratch storage when a shuffled codec encounters PWS1.
	scratch []byte

	// remaining counts the bytes that may still be appended.
	remaining uint64

	// shuffledBudget holds the total PWS1 decoded byte allowance.
	shuffledBudget uint64

	// prefixLen counts the bytes preceding the decoded stream.
	prefixLen int

	// allowShuffled enables the PWS1 check until the magic bytes are available.
	allowShuffled bool

	// switchedScratch reports that decoding redirected from destination into scratch.
	switchedScratch bool

	// exceeded records a size failure even when the decoder reports a short write.
	exceeded bool
}

// Write appends a decoded block when the entire block fits within the active budget.
//
// Takes block ([]byte) which holds the next decoded bytes.
//
// Returns int which counts the bytes appended.
// Returns error which is wire.ErrLimitExceeded when the block exceeds the budget.
func (w *frameWriter) Write(block []byte) (int, error) {
	if w.allowShuffled && len(block) > 0 {
		w.detectShuffledMagic(block)
	}
	if uint64(len(block)) > w.remaining {
		w.exceeded = true
		return 0, wire.ErrLimitExceeded
	}
	w.remaining -= uint64(len(block))
	w.data = append(w.data, block...)
	return len(block), nil
}

// detectShuffledMagic moves the output to scratch when the stream starts with PWS1.
//
// It also grants the PWS1 framing allowance. Any magic bytes from earlier short blocks are
// cleared, so the caller's buffer never keeps PWS1 bytes.
//
// Takes block ([]byte) which holds the next decoded chunk.
func (w *frameWriter) detectShuffledMagic(block []byte) {
	decoded := w.data[w.prefixLen:]
	if len(decoded)+len(block) < len(shuffledMagic) {
		return
	}
	var magic [len(shuffledMagic)]byte
	copied := copy(magic[:], decoded)
	copy(magic[copied:], block)
	w.allowShuffled = false
	if string(magic[:]) == shuffledMagic {
		w.scratch = append(w.scratch[:0], decoded...)
		clear(decoded)
		w.data = w.scratch
		w.prefixLen = 0
		w.switchedScratch = true
		if w.shuffledBudget >= uint64(len(decoded)) {
			w.remaining = w.shuffledBudget - uint64(len(decoded))
		} else {
			w.remaining = 0
		}
	}
}

// WithLevel selects the Zstandard compression level. Codec creation fails with
// ErrInvalidLevel if the final level is unrecognised.
//
// Takes level (EncoderLevel) which selects LevelFastest, LevelDefault, LevelBetter or
// LevelBest.
//
// Returns Option which sets the encoder level.
func WithLevel(level EncoderLevel) Option {
	return func(config *codecConfig) {
		config.level = level
	}
}

// WithMaxRetainedScratch limits the scratch capacity a shuffled codec retains between
// calls.
//
// The codec drops larger buffers after use. Plain codecs do not use scratch storage.
//
// Takes limit (int) which sets the byte limit or selects DefaultMaxRetainedScratch when
// non-positive.
//
// Returns Option which sets the retention threshold.
func WithMaxRetainedScratch(limit int) Option {
	return func(config *codecConfig) {
		config.maxRetainedScratch = limit
	}
}

// WithRawDictionary copies the raw history bytes for both compression and decompression.
//
// Callers may reuse the original slice as soon as WithRawDictionary returns. An empty
// slice clears any previously selected dictionary.
//
// Takes dictionary ([]byte) which supplies the raw history bytes.
//
// Returns Option which configures the raw dictionary on a new Codec.
func WithRawDictionary(dictionary []byte) Option {
	cloned := slices.Clone(dictionary)
	return func(config *codecConfig) {
		config.dictionary = cloned
	}
}

// decoderError classifies a Zstandard decoder failure.
//
// Takes err (error) which is the non-nil decoder error.
//
// Returns error which wraps err and wire.ErrLimitExceeded for window or decoder size
// limits, or err and ErrCorrupt for other failures.
func decoderError(err error) error {
	if errors.Is(err, zstd.ErrWindowSizeExceeded) || errors.Is(err, zstd.ErrDecoderSizeExceeded) {
		return fmt.Errorf("%w: %w", wire.ErrLimitExceeded, err)
	}
	return fmt.Errorf("%w: %w", ErrCorrupt, err)
}

// encoderLevelValid reports whether level is a recognised EncoderLevel constant.
//
// Takes level (EncoderLevel) which selects a compression speed and ratio trade-off.
//
// Returns bool which is true for LevelDefault, LevelFastest, LevelBetter and LevelBest.
//
//rocq:inline claim=P-ZSTD-LIFECYCLE
//rocq:allocates 0 claim=P-ZSTD-LIFECYCLE
//rocq:nopanic claim=P-ZSTD-LIFECYCLE
//rocq:ensures result == (level == LevelDefault || level == LevelFastest || level == LevelBetter || level == LevelBest) claim=P-ZSTD-LIFECYCLE
//rocq:proof rocq/proofs/encoderLevelValid.v#encoderLevelValid_contract
func encoderLevelValid(level EncoderLevel) bool {
	return level == LevelDefault || level == LevelFastest || level == LevelBetter || level == LevelBest
}

// zstdEncoderLevel converts a public EncoderLevel to its klauspost/compress constant.
//
// Takes level (EncoderLevel) which selects the requested compression trade-off.
//
// Returns zstd.EncoderLevel which matches level or defaults to zstd.SpeedDefault on
// error.
// Returns error which is ErrInvalidLevel for an unrecognised level.
//
//rocq:allocates 0 claim=P-ZSTD-LIFECYCLE
func zstdEncoderLevel(level EncoderLevel) (zstd.EncoderLevel, error) {
	if !encoderLevelValid(level) {
		return zstd.SpeedDefault, ErrInvalidLevel
	}
	switch level {
	case LevelFastest:
		return zstd.SpeedFastest, nil
	case LevelDefault:
		return zstd.SpeedDefault, nil
	case LevelBetter:
		return zstd.SpeedBetterCompression, nil
	case LevelBest:
		return zstd.SpeedBestCompression, nil
	default:
		return zstd.SpeedDefault, ErrInvalidLevel
	}
}

// maxCompressedSizeCore computes the compressed input limit in bytes for a frame size
// ceiling and shuffle mode.
//
// Takes maxBytes (uint64) which limits the decoded PWK1 frame length.
// Takes shuffled (bool) which adds the PWS1 framing allowance when true.
//
// Returns int which gives the compressed bound capped at math.MaxInt.
//
//rocq:inline claim=P-ZSTD-FRAMING
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:nopanic claim=P-ZSTD-FRAMING
//rocq:requires maxBytes <= wire.MaxWireBytesV1 claim=P-ZSTD-FRAMING
//rocq:ensures result >= framingAllowance claim=P-ZSTD-FRAMING
//rocq:ensures uint64(result) <= math.MaxInt claim=P-ZSTD-FRAMING
//rocq:ensures !shuffled ==> uint64(result) <= maxBytes+maxBytes/overheadInterval+framingAllowance claim=P-ZSTD-FRAMING
//rocq:ensures !shuffled && uint64(result) < math.MaxInt ==> uint64(result) == maxBytes+maxBytes/overheadInterval+framingAllowance claim=P-ZSTD-FRAMING
//rocq:ensures !shuffled && maxBytes+maxBytes/overheadInterval+framingAllowance > math.MaxInt ==> result == math.MaxInt claim=P-ZSTD-FRAMING
//rocq:ensures shuffled ==> uint64(result) <= (maxBytes+maxBytes/16)+(maxBytes+maxBytes/16)/overheadInterval+framingAllowance claim=P-ZSTD-FRAMING
//rocq:ensures shuffled && uint64(result) < math.MaxInt ==> uint64(result) == (maxBytes+maxBytes/16)+(maxBytes+maxBytes/16)/overheadInterval+framingAllowance claim=P-ZSTD-FRAMING
//rocq:ensures shuffled && (maxBytes+maxBytes/16)+(maxBytes+maxBytes/16)/overheadInterval+framingAllowance > math.MaxInt ==> result == math.MaxInt claim=P-ZSTD-FRAMING
//rocq:proof rocq/proofs/maxCompressedSizeCore.v#maxCompressedSizeCore_contract
func maxCompressedSizeCore(maxBytes uint64, shuffled bool) int {
	maxDecoded := maxBytes
	if shuffled {
		maxDecoded += pws1Overhead(maxDecoded)
	}
	bound := compressedBound(maxDecoded)
	if bound > math.MaxInt {
		return math.MaxInt
	}
	return int(bound)
}

// compressedBound allows for Zstandard framing and block headers.
//
// Takes size (uint64) which counts uncompressed frame bytes.
//
// Returns uint64 which bounds the encoded length before platform limits.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:nopanic claim=P-ZSTD-FRAMING
//rocq:requires size <= math.MaxUint64/2 claim=P-ZSTD-FRAMING
//rocq:ensures result == size + size/overheadInterval + framingAllowance claim=P-ZSTD-FRAMING
//rocq:ensures result >= size + framingAllowance claim=P-ZSTD-FRAMING
//rocq:proof rocq/proofs/compressedBound.v#compressedBound_contract
func compressedBound(size uint64) uint64 {
	return size + size/overheadInterval + framingAllowance
}

// pws1Overhead bounds the extra bytes PWS1 mode tags and delta masks can add.
//
// Takes size (uint64) which counts the maximum PWK1 frame bytes.
//
// Returns uint64 which bounds the extra framing overhead.
//
//rocq:allocates 0 claim=P-ZSTD-FRAMING
//rocq:nopanic claim=P-ZSTD-FRAMING
//rocq:ensures result == size / 16 claim=P-ZSTD-FRAMING
//rocq:ensures result <= size claim=P-ZSTD-FRAMING
//rocq:proof rocq/proofs/pws1Overhead.v#pws1Overhead_contract
func pws1Overhead(size uint64) uint64 {
	return size >> pws1OverheadShift
}
