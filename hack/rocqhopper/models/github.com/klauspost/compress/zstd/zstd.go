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

// Package zstd describes resource ownership of klauspost/compress/zstd encoders and
// decoders for the RocqHopper checker.
//
//rocq:model module=github.com/klauspost/compress versions=">=1.17.0,<2.0.0" status=assumed
package zstd

import "io"

// EOption configures an Encoder.
type EOption func(*encoderOptions) error

// DOption configures a Decoder.
type DOption func(*decoderOptions) error

// Encoder compresses data streams and holds pooled buffers that must be released.
type Encoder struct{}

// NewWriter creates a new Encoder writing to w.
//
// Takes w (io.Writer) which receives streamed compressed output, or nil.
// Takes opts (...EOption) which configure compression settings.
//
// Returns *Encoder which the caller must close after use.
// Returns error which reports invalid options.
//
//rocq:owns result.0
func NewWriter(w io.Writer, opts ...EOption) (*Encoder, error)

// Close releases encoder resources.
//
// Returns error which reports a flush or close failure.
//
//rocq:releases self
func (*Encoder) Close() error

// Decoder decompresses data streams and holds pooled buffers that must be released.
type Decoder struct{}

// NewReader creates a new Decoder reading from r.
//
// Takes r (io.Reader) which supplies streamed compressed input, or nil.
// Takes opts (...DOption) which configure decompression settings.
//
// Returns *Decoder which the caller must close after use.
// Returns error which reports invalid options.
//
//rocq:owns result.0
func NewReader(r io.Reader, opts ...DOption) (*Decoder, error)

// Close releases decoder resources.
//
//rocq:releases self
func (*Decoder) Close()

// encoderOptions holds encoder configuration.
type encoderOptions struct{}

// decoderOptions holds decoder configuration.
type decoderOptions struct{}
