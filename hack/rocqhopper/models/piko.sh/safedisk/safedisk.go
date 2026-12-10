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

// Package safedisk describes resource ownership for the RocqHopper checker.
//
//rocq:model module=piko.sh/safedisk versions=">=0.3.0,<1.0.0" status=assumed
package safedisk

import (
	"context"
	"io/fs"
)

// Mode selects read-only or read-write access.
type Mode uint8

// Option configures checks on sandbox operations.
type Option func(*sandboxOptions)

// FactoryConfig configures a sandbox factory.
type FactoryConfig struct{}

// Factory opens sandboxes for named purposes.
type Factory interface {
	// Create opens a sandbox for a named purpose.
	//
	// Takes purpose (string) which selects the filesystem policy.
	// Takes path (string) which identifies the sandbox root.
	// Takes mode (Mode) which requests read-only or read-write access.
	//
	// Returns Sandbox which the caller must close after use.
	// Returns error which reports a rejected path or a failure to open the root.
	//
	//rocq:owns result.0
	Create(purpose string, path string, mode Mode) (Sandbox, error)

	// MustCreate opens a sandbox and panics if creation fails.
	//
	// Takes purpose (string) which selects the filesystem policy.
	// Takes path (string) which identifies the sandbox root.
	// Takes mode (Mode) which requests read-only or read-write access.
	//
	// Returns Sandbox which the caller must close after use.
	//
	//rocq:owns result
	MustCreate(purpose string, path string, mode Mode) Sandbox
}

// NewFactory creates a sandbox factory from config.
//
// Takes config (FactoryConfig) which configures allowed paths and confinement checks.
//
// Returns Factory which creates confined sandboxes.
// Returns error which reports invalid configuration.
//
//rocq:inert -- factory constructor does not release or retain caller resources
func NewFactory(config FactoryConfig) (Factory, error)

// NewCLIFactory creates a sandbox factory rooted at cwd.
//
// Takes cwd (string) which sets the working directory.
//
// Returns Factory which creates confined sandboxes.
// Returns error which reports an invalid working directory.
//
//rocq:inert -- factory constructor does not release or retain caller resources
func NewCLIFactory(cwd string) (Factory, error)

// Sandbox models ownership of a directory and its open handles.
type Sandbox interface {
	// Open opens a file for reading.
	//
	// Takes name (string) which names the file relative to the sandbox.
	//
	// Returns FileHandle which the caller must close after use.
	// Returns error which reports a rejected path or a failed open.
	//
	//rocq:owns result.0
	Open(name string) (FileHandle, error)

	// Create opens a new or truncated file for writing.
	//
	// Takes name (string) which names the file relative to the sandbox.
	//
	// Returns FileHandle which the caller must close after use.
	// Returns error which reports a rejected path or a failed creation.
	//
	//rocq:owns result.0
	Create(name string) (FileHandle, error)

	// OpenFile opens a file with the requested flags and permissions.
	//
	// Takes name (string) which names the file relative to the sandbox.
	// Takes flag (int) which selects the access and creation behaviour.
	// Takes perm (fs.FileMode) which sets permissions for a new file.
	//
	// Returns FileHandle which the caller must close after use.
	// Returns error which reports a rejected path or a failed open.
	//
	//rocq:owns result.0
	OpenFile(name string, flag int, perm fs.FileMode) (FileHandle, error)

	// CreateTemp creates a uniquely named temporary file.
	//
	// Takes directory (string) which selects the parent inside the sandbox.
	// Takes pattern (string) which supplies the filename pattern.
	//
	// Returns FileHandle which the caller must close after use.
	// Returns error which reports a failed creation.
	//
	//rocq:owns result.0
	CreateTemp(directory, pattern string) (FileHandle, error)

	// OpenRoot opens an existing child directory as a separate sandbox.
	//
	// Takes directory (string) which identifies the child directory.
	// Takes mode (Mode) which requests read-only or read-write access.
	//
	// Returns Sandbox which the caller must close after use.
	// Returns error which reports a rejected path or a failure to open the root.
	//
	//rocq:owns result.0
	OpenRoot(directory string, mode Mode) (Sandbox, error)

	// ReadFile reads a file within the sandbox without closing the sandbox.
	//
	// Takes name (string) which names the file relative to the sandbox.
	//
	// Returns []byte which holds the file contents.
	// Returns error which reports a rejected path or read failure.
	//
	//rocq:borrows self
	ReadFile(name string) ([]byte, error)

	// ReadFileLimit reads a bounded file within the sandbox.
	//
	// Takes name (string) which names the file relative to the sandbox.
	// Takes maxBytes (int64) which caps the bytes read.
	//
	// Returns []byte which holds the file contents.
	// Returns int64 which reports the file size.
	// Returns error which reports a rejected path, limit breach or read failure.
	//
	//rocq:borrows self
	ReadFileLimit(name string, maxBytes int64) ([]byte, int64, error)

	// Stat returns metadata for a path inside the sandbox.
	//
	// Takes name (string) which names the entry relative to the sandbox.
	//
	// Returns fs.FileInfo which describes the entry.
	// Returns error which reports a rejected path or stat failure.
	//
	//rocq:borrows self
	Stat(name string) (fs.FileInfo, error)

	// Lstat returns metadata without following a trailing symlink.
	//
	// Takes name (string) which names the entry relative to the sandbox.
	//
	// Returns fs.FileInfo which describes the entry.
	// Returns error which reports a rejected path or stat failure.
	//
	//rocq:borrows self
	Lstat(name string) (fs.FileInfo, error)

	// ReadDir lists a directory inside the sandbox.
	//
	// Takes name (string) which names the directory relative to the sandbox.
	//
	// Returns []fs.DirEntry which lists the entries.
	// Returns error which reports a rejected path or read failure.
	//
	//rocq:borrows self
	ReadDir(name string) ([]fs.DirEntry, error)

	// WriteFile writes data to a file inside the sandbox.
	//
	// Takes name (string) which names the file relative to the sandbox.
	// Takes data ([]byte) which supplies the file contents.
	// Takes perm (fs.FileMode) which sets permissions for a new file.
	//
	// Returns error which reports a rejected path or write failure.
	//
	//rocq:borrows self
	//rocq:borrows data
	WriteFile(name string, data []byte, perm fs.FileMode) error

	// WriteFileAtomic writes data atomically inside the sandbox.
	//
	// Takes name (string) which names the target file relative to the sandbox.
	// Takes data ([]byte) which supplies the file contents.
	// Takes perm (fs.FileMode) which sets permissions for the target file.
	//
	// Returns error which reports a rejected path or atomic write failure.
	//
	//rocq:borrows self
	//rocq:borrows data
	WriteFileAtomic(name string, data []byte, perm fs.FileMode) error

	// Mkdir creates a directory inside the sandbox.
	//
	// Takes name (string) which names the directory relative to the sandbox.
	// Takes perm (fs.FileMode) which sets the directory permissions.
	//
	// Returns error which reports a rejected path or creation failure.
	//
	//rocq:borrows self
	Mkdir(name string, perm fs.FileMode) error

	// MkdirAll creates a directory hierarchy inside the sandbox.
	//
	// Takes path (string) which names the directory path relative to the sandbox.
	// Takes perm (fs.FileMode) which sets the directory permissions.
	//
	// Returns error which reports a rejected path or creation failure.
	//
	//rocq:borrows self
	MkdirAll(path string, perm fs.FileMode) error

	// Remove deletes a file or empty directory inside the sandbox.
	//
	// Takes name (string) which names the entry relative to the sandbox.
	//
	// Returns error which reports a rejected path or removal failure.
	//
	//rocq:borrows self
	Remove(name string) error

	// RemoveAll deletes a path and its children inside the sandbox.
	//
	// Takes path (string) which names the path relative to the sandbox.
	//
	// Returns error which reports a rejected path or removal failure.
	//
	//rocq:borrows self
	RemoveAll(path string) error

	// Rename moves a path within the sandbox.
	//
	// Takes oldpath (string) which names the source path.
	// Takes newpath (string) which names the destination path.
	//
	// Returns error which reports a rejected path or rename failure.
	//
	//rocq:borrows self
	Rename(oldpath, newpath string) error

	// Root returns the absolute root path of the sandbox.
	//
	// Returns string which is the sandbox root directory.
	//
	//rocq:borrows self
	Root() string

	// Close releases the open handle.
	//
	// Returns error which reports a failure to close the handle.
	//
	//rocq:releases self
	Close() error
}

// NewSandbox confines file operations to a directory.
//
// Takes directory (string) which names the sandbox root.
// Takes mode (Mode) which requests read-only or read-write access.
//
// Returns Sandbox which the caller must close after use.
// Returns error which reports a rejected path or a failure to open the root.
//
//rocq:owns result.0
func NewSandbox(directory string, mode Mode) (Sandbox, error)

// NewSandboxWithOptions confines file operations to a directory.
//
// Takes directory (string) which names the sandbox root.
// Takes mode (Mode) which requests read-only or read-write access.
// Takes options (...Option) which configure additional filesystem checks.
//
// Returns Sandbox which the caller must close after use.
// Returns error which reports a rejected path or a failure to open the root.
//
//rocq:owns result.0
func NewSandboxWithOptions(directory string, mode Mode, options ...Option) (Sandbox, error)

// NewNoOpSandbox opens a sandbox without directory confinement.
//
// Takes directory (string) which names the sandbox root.
// Takes mode (Mode) which requests read-only or read-write access.
//
// Returns Sandbox which the caller must close after use.
// Returns error which reports a rejected path or a failure to open the root.
//
//rocq:owns result.0
func NewNoOpSandbox(directory string, mode Mode) (Sandbox, error)

// NewNoOpSandboxWithOptions opens a sandbox without directory confinement.
//
// Takes directory (string) which names the sandbox root.
// Takes mode (Mode) which requests read-only or read-write access.
// Takes options (...Option) which configure additional filesystem checks.
//
// Returns Sandbox which the caller must close after use.
// Returns error which reports a rejected path or a failure to open the root.
//
//rocq:owns result.0
func NewNoOpSandboxWithOptions(directory string, mode Mode, options ...Option) (Sandbox, error)

// FileHandle owns an open file until Close.
type FileHandle interface {
	// Read reads bytes from the open handle.
	//
	// Takes p ([]byte) which receives the read bytes.
	//
	// Returns int which is the byte count read.
	// Returns error which reports a read failure or EOF.
	//
	//rocq:borrows self
	//rocq:borrows p
	Read(p []byte) (int, error)

	// Write writes bytes to the open handle.
	//
	// Takes p ([]byte) which supplies the bytes to write.
	//
	// Returns int which is the byte count written.
	// Returns error which reports a write failure.
	//
	//rocq:borrows self
	//rocq:borrows p
	Write(p []byte) (int, error)

	// Sync flushes the file to stable storage.
	//
	// Returns error which reports a sync failure.
	//
	//rocq:borrows self
	Sync() error

	// Stat returns metadata for the open handle.
	//
	// Returns fs.FileInfo which describes the handle.
	// Returns error which reports a stat failure.
	//
	//rocq:borrows self
	Stat() (fs.FileInfo, error)

	// ReadDir reads entries from an open directory handle.
	//
	// Takes n (int) which caps the entry count returned.
	//
	// Returns []fs.DirEntry which lists the entries.
	// Returns error which reports a directory read failure.
	//
	//rocq:borrows self
	ReadDir(n int) ([]fs.DirEntry, error)

	// Close releases the open handle.
	//
	// Returns error which reports a failure to close the handle.
	//
	//rocq:releases self
	Close() error
}

// sandboxOptions holds the selected filesystem checks.
type sandboxOptions struct{}

// IsEscape reports whether err denotes a sandbox escape error.
//
// Takes err (error) which is the error to inspect.
//
// Returns bool which is true when err represents a sandbox escape.
//
//rocq:inert -- pure error predicate with no resource side effects
func IsEscape(err error) bool

// IsNotExist reports whether err denotes a missing path error.
//
// Takes err (error) which is the error to inspect.
//
// Returns bool which is true when err represents a missing path.
//
//rocq:inert -- pure error predicate with no resource side effects
func IsNotExist(err error) bool

// ReadDirLimit lists at most maxEntries entries of a directory inside sandbox.
//
// Takes sandbox (Sandbox) which confines the listing.
// Takes name (string) which names the directory relative to the sandbox.
// Takes maxEntries (int) which caps the number of entries.
//
// Returns []fs.DirEntry which lists the entries.
// Returns error which reports a rejected path, limit breach, cancellation or read
// failure.
//
//rocq:borrows sandbox
func ReadDirLimit(ctx context.Context, sandbox Sandbox, name string, maxEntries int) ([]fs.DirEntry, error)
