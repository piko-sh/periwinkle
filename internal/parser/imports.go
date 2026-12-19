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

package parser

import (
	"context"
	"errors"
	"fmt"
	"path"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

	"piko.sh/periwinkle/internal/schema"
)

const (
	// entryModuleKey identifies the root schema when its filename is not a clean relative
	// path.
	entryModuleKey = "<entry>"

	// asciiControlLimit is the first printable ASCII byte (space).
	asciiControlLimit = 0x20

	// asciiDelete is the ASCII DEL control byte.
	asciiDelete = 0x7f

	// forbiddenImportPathCharacters lists characters that an import path may not contain
	// because file systems or shells treat them specially.
	forbiddenImportPathCharacters = "\\:<>\"|?*"

	// currentDirectoryPrefix is the redundant leading segment stripped from entry filenames.
	currentDirectoryPrefix = "./"

	// fallbackPrefix starts a path-derived prefix that would otherwise be empty or start
	// with a digit.
	fallbackPrefix = "Import"
)

// budgetedSchemaLoader is an optional SchemaLoader extension that accepts the number of
// bytes the parser can still accept, so a loader can stop reading early.
type budgetedSchemaLoader interface {
	// LoadSchemaWithLimit reads importPath, reading at most maxBytes bytes.
	//
	// Takes importPath (string) which names the clean relative schema file.
	// Takes maxBytes (int) which caps the accepted file size.
	//
	// Returns []byte which contains the file contents on success.
	// Returns error which wraps ErrLimitExceeded when the file holds more than maxBytes
	// bytes, or reports a loader failure.
	LoadSchemaWithLimit(ctx context.Context, importPath string, maxBytes int) ([]byte, error)
}

// importOrigin uniquely identifies one type declaration by its source module and name.
type importOrigin struct {
	// file names the canonical module key declaring the symbol.
	file string

	// name names the symbol as originally written in that module.
	name string
}

// visibleLookup describes the result of looking up one bare type name in a module.
type visibleLookup struct {
	// origin identifies the chosen declaration when found is true.
	origin importOrigin

	// conflict identifies a second declaration at the same distance when ambiguous is true.
	conflict importOrigin

	// found reports whether exactly one nearest declaration exists.
	found bool

	// ambiguous reports whether two or more declarations share the nearest distance.
	ambiguous bool
}

// pendingQualifiedName records a declaration that needs an alias-prefixed name.
type pendingQualifiedName struct {
	// origin identifies the declaration.
	origin importOrigin

	// position locates the declaration for collision diagnostics.
	position schema.Position
}

// parsedModule stores one parsed schema and its direct import edges.
type parsedModule struct {
	// schema holds the parsed declarations before cross-file flattening.
	schema *schema.Schema

	// aliases maps local import aliases to canonical target module keys.
	aliases map[string]string

	// declared records top-level type names declared directly in this module.
	declared map[string]bool

	// key uniquely identifies this module in the import graph.
	key string

	// unaliased lists canonical target module keys imported without an alias.
	unaliased []string
}

// importResolver loads, validates and flattens compile-time schema imports.
type importResolver struct {
	// modules caches every loaded module keyed by canonical path.
	modules map[string]*parsedModule

	// activeSet tracks modules currently on the DFS stack for cycle detection.
	activeSet map[string]bool

	// failed records module keys whose loading or parsing already failed.
	failed map[string]bool

	// usedNames maps flattened target type names to their originating declaration.
	usedNames map[string]importOrigin

	// originToFlat maps each originating declaration to its assigned flattened name.
	originToFlat map[importOrigin]string

	// preferredAlias records the smallest alias under which each module was imported.
	preferredAlias map[string]string

	// unaliasedReachable marks modules reachable through unaliased edges from the entry.
	unaliasedReachable map[string]bool

	// declaredBy maps each declared type name to the sorted keys of modules declaring it.
	declaredBy map[string][]string

	// distances caches, per module key, the unaliased edge distance to every reachable
	// module.
	distances map[string]map[string]int

	// activeStack preserves the current DFS chain for cycle diagnostics.
	activeStack []string

	// sortedKeys lists imported module keys in byte order, so naming and flattening do not
	// depend on import statement order.
	sortedKeys []string

	// diagnostics collects import errors up to options.MaxDiagnostics.
	diagnostics []schema.Diagnostic

	// options holds the normalised parser and import resource limits.
	options ParseOptions

	// importedFiles counts distinct imported files loaded so far.
	importedFiles int

	// totalBytes counts cumulative source bytes across entry and imported schemas.
	totalBytes int

	// totalDeclarations counts cumulative top-level declarations across all modules.
	totalDeclarations int

	// totalFields counts cumulative fields, values and variants across all modules.
	totalFields int

	// limitExceeded records whether any import resource budget was exceeded.
	limitExceeded bool
}

// report appends one diagnostic unless the diagnostic cap has been passed.
//
// One diagnostic beyond the cap is kept so schema.LimitDiagnostics can add its omission
// notice.
//
// Takes code (string) which identifies the diagnostic code.
// Takes position (schema.Position) which locates the offending source item.
// Takes message (string) which explains the failure.
func (r *importResolver) report(code string, position schema.Position, message string) {
	if len(r.diagnostics) > r.options.MaxDiagnostics {
		return
	}
	r.diagnostics = append(r.diagnostics, newDiagnostic(code, position, message))
}

// reportLimit records a resource limit diagnostic and halts further loading.
//
// Takes position (schema.Position) which locates the offending import.
// Takes message (string) which explains the exceeded limit.
func (r *importResolver) reportLimit(position schema.Position, message string) {
	if r.limitExceeded {
		return
	}
	r.limitExceeded = true
	r.report(schema.CodeLimit, position, message)
}

// loadEdges recursively loads and parses every import declared by module.
//
// Takes module (*parsedModule) which supplies the import statements to resolve.
// Takes depth (int) which counts the current import nesting depth.
//
// Returns error which reports context cancellation.
func (r *importResolver) loadEdges(ctx context.Context, module *parsedModule, depth int) error {
	for index := range module.schema.Imports {
		if err := context.Cause(ctx); err != nil {
			return err
		}
		if r.limitExceeded {
			return nil
		}
		if err := r.loadOneImport(ctx, module, &module.schema.Imports[index], depth); err != nil {
			return err
		}
	}
	return nil
}

// loadOneImport validates and loads a single import directive on module.
//
// Takes module (*parsedModule) which owns the import directive.
// Takes importDeclaration (*schema.ImportDeclaration) which describes the import path and
// optional alias.
// Takes depth (int) which counts the enclosing import nesting depth.
//
// Returns error which reports context cancellation.
func (r *importResolver) loadOneImport(
	ctx context.Context,
	module *parsedModule,
	importDeclaration *schema.ImportDeclaration,
	depth int,
) error {
	cleanPath, ok := ValidateImportPath(importDeclaration.Path)
	if !ok {
		r.report(
			schema.CodeInvalidImportPath,
			importDeclaration.Position,
			fmt.Sprintf("invalid import path %s", schema.QuotedPreview(importDeclaration.Path)),
		)
		return nil
	}
	if alias := importDeclaration.Alias; alias != "" {
		if existing, duplicate := module.aliases[alias]; duplicate {
			r.report(
				schema.CodeImportNameCollision,
				importDeclaration.Position,
				fmt.Sprintf("duplicate import alias %q (already bound to %s)", alias, schema.QuotedPreview(existing)),
			)
			return nil
		}
		module.aliases[alias] = cleanPath
		if existing, exists := r.preferredAlias[cleanPath]; !exists || alias < existing {
			r.preferredAlias[cleanPath] = alias
		}
	} else if !slices.Contains(module.unaliased, cleanPath) {
		module.unaliased = append(module.unaliased, cleanPath)
	}

	if r.activeSet[cleanPath] {
		r.report(
			schema.CodeImportCycle,
			importDeclaration.Position,
			fmt.Sprintf("cyclic schema import: %s", formatCycle(r.activeStack, cleanPath)),
		)
		return nil
	}
	if _, alreadyLoaded := r.modules[cleanPath]; alreadyLoaded || r.failed[cleanPath] {
		return nil
	}
	if depth+1 > r.options.MaxImportDepth {
		r.reportLimit(importDeclaration.Position, fmt.Sprintf("schema import depth exceeds limit %d", r.options.MaxImportDepth))
		return nil
	}
	return r.fetchAndParse(ctx, cleanPath, importDeclaration.Position, depth+1)
}

// fetchAndParse reads one imported schema via ImportLoader and parses its edges.
//
// Takes cleanPath (string) which identifies the validated relative schema path.
// Takes position (schema.Position) which locates the requesting import directive.
// Takes depth (int) which records the nesting depth of the imported file.
//
// Returns error which reports context cancellation.
func (r *importResolver) fetchAndParse(
	ctx context.Context,
	cleanPath string,
	position schema.Position,
	depth int,
) error {
	if r.options.ImportLoader == nil {
		r.report(
			schema.CodeInvalidImportPath,
			position,
			fmt.Sprintf("cannot resolve import %s without an import loader", schema.QuotedPreview(cleanPath)),
		)
		return nil
	}
	if r.importedFiles >= r.options.MaxImportedFiles {
		r.reportLimit(position, fmt.Sprintf("imported schema file count exceeds limit %d", r.options.MaxImportedFiles))
		return nil
	}
	remaining := min(r.options.MaxSchemaBytes, r.options.MaxTotalSchemaBytes-r.totalBytes)
	if remaining < 0 {
		r.reportLimit(position, fmt.Sprintf("total imported schema bytes exceed limit %d", r.options.MaxTotalSchemaBytes))
		return nil
	}
	r.importedFiles++

	source, err := r.loadSource(ctx, cleanPath, remaining)
	if err != nil {
		if cause := context.Cause(ctx); cause != nil {
			return cause
		}
		r.failed[cleanPath] = true
		if errors.Is(err, ErrLimitExceeded) {
			r.reportLimit(position, fmt.Sprintf("imported schema %s exceeds a size limit: %v", schema.QuotedPreview(cleanPath), err))
			return nil
		}
		r.report(
			schema.CodeUnresolvedImport,
			position,
			fmt.Sprintf("cannot load imported schema %s: %v", schema.QuotedPreview(cleanPath), err),
		)
		return nil
	}
	if len(source) > r.options.MaxTotalSchemaBytes-r.totalBytes {
		r.failed[cleanPath] = true
		r.reportLimit(position, fmt.Sprintf("total imported schema bytes exceed limit %d", r.options.MaxTotalSchemaBytes))
		return nil
	}
	r.totalBytes += len(source)
	return r.parseImported(ctx, cleanPath, source, position, depth)
}

// parseImported parses one loaded schema, checks it and loads its own imports.
//
// Takes cleanPath (string) which identifies the validated relative schema path.
// Takes source ([]byte) which holds the loaded schema text.
// Takes position (schema.Position) which locates the requesting import directive.
// Takes depth (int) which records the nesting depth of the imported file.
//
// Returns error which reports context cancellation.
func (r *importResolver) parseImported(
	ctx context.Context,
	cleanPath string,
	source []byte,
	position schema.Position,
	depth int,
) error {
	file, parseErr := parseInternal(ctx, cleanPath, source, r.options)
	if parseErr != nil {
		if cause := context.Cause(ctx); cause != nil {
			return cause
		}
		r.failed[cleanPath] = true
		r.absorbParseError(parseErr, cleanPath, position)
		return nil
	}
	if !r.addModuleTotals(file.schema, position) {
		r.failed[cleanPath] = true
		return nil
	}
	if file.schema.Emit != nil {
		r.report(
			schema.CodeImportedEmitBlock,
			file.schema.Emit.Position,
			fmt.Sprintf("imported schema %s declares an emit block; only the entry schema may configure generation", schema.QuotedPreview(cleanPath)),
		)
	}

	imported := newParsedModule(cleanPath, file.schema)
	r.modules[cleanPath] = imported

	r.activeSet[cleanPath] = true
	r.activeStack = append(r.activeStack, cleanPath)
	err := r.loadEdges(ctx, imported, depth)
	r.activeStack = r.activeStack[:len(r.activeStack)-1]
	delete(r.activeSet, cleanPath)
	return err
}

// loadSource reads one imported schema, passing the remaining byte budget when the loader
// accepts it.
//
// Takes cleanPath (string) which identifies the validated relative schema path.
// Takes maxBytes (int) which bounds the accepted file size.
//
// Returns []byte which holds the schema source.
// Returns error which reports loader failures.
func (r *importResolver) loadSource(ctx context.Context, cleanPath string, maxBytes int) ([]byte, error) {
	if budgeted, ok := r.options.ImportLoader.(budgetedSchemaLoader); ok {
		return budgeted.LoadSchemaWithLimit(ctx, cleanPath, maxBytes)
	}
	return r.options.ImportLoader.LoadSchema(ctx, cleanPath)
}

// addModuleTotals adds the declaration and field counts of parsed to the running totals.
//
// Takes parsed (*schema.Schema) which supplies the declarations of one module.
// Takes position (schema.Position) which locates the requesting import directive.
//
// Returns bool which is false when a total exceeds its limit.
func (r *importResolver) addModuleTotals(parsed *schema.Schema, position schema.Position) bool {
	r.totalDeclarations += countSchemaDeclarations(parsed)
	if r.totalDeclarations > r.options.MaxDeclarations {
		r.reportLimit(position, fmt.Sprintf("total declaration count across imports exceeds limit %d", r.options.MaxDeclarations))
		return false
	}
	r.totalFields += countSchemaFields(parsed)
	if r.totalFields > r.options.MaxFields {
		r.reportLimit(position, fmt.Sprintf("total field and variant count across imports exceeds limit %d", r.options.MaxFields))
		return false
	}
	return true
}

// absorbParseError copies diagnostics from an imported file parse failure.
//
// Takes err (error) which is the error returned by parseInternal.
// Takes cleanPath (string) which names the imported file.
// Takes position (schema.Position) which locates the import directive.
func (r *importResolver) absorbParseError(err error, cleanPath string, position schema.Position) {
	parsedErr, ok := errors.AsType[*ParseError](err)
	if !ok || len(parsedErr.Diagnostics) == 0 {
		r.report(
			schema.CodeUnresolvedImport,
			position,
			fmt.Sprintf("failed to parse imported schema %s: %v", schema.QuotedPreview(cleanPath), err),
		)
		return
	}
	if errors.Is(parsedErr.Cause, ErrLimitExceeded) {
		r.limitExceeded = true
	}
	for _, diagnostic := range parsedErr.Diagnostics {
		r.report(diagnostic.Code, diagnostic.Position, diagnostic.Message)
	}
}

// indexModules records the sorted module keys and, for each type name, the modules that
// declare it.
//
// Takes entry (*parsedModule) which is the root schema module.
func (r *importResolver) indexModules(entry *parsedModule) {
	r.sortedKeys = make([]string, 0, len(r.modules))
	for key := range r.modules {
		if key != entry.key {
			r.sortedKeys = append(r.sortedKeys, key)
		}
	}
	slices.Sort(r.sortedKeys)
	for _, key := range slices.Concat([]string{entry.key}, r.sortedKeys) {
		for name := range r.modules[key].declared {
			r.declaredBy[name] = append(r.declaredBy[name], key)
		}
	}
	for name := range r.declaredBy {
		slices.Sort(r.declaredBy[name])
	}
}

// markUnaliasedReachable marks all modules reachable via unaliased edges from entry.
//
// Takes entry (*parsedModule) which starts the traversal.
func (r *importResolver) markUnaliasedReachable(entry *parsedModule) {
	for key := range r.unaliasedDistances(entry) {
		r.unaliasedReachable[key] = true
	}
}

// unaliasedDistances returns the number of unaliased import edges from module to every
// module it reaches through them, excluding module itself.
//
// Takes module (*parsedModule) which starts the traversal.
//
// Returns map[string]int which maps module keys to their distance.
func (r *importResolver) unaliasedDistances(module *parsedModule) map[string]int {
	if cached, ok := r.distances[module.key]; ok {
		return cached
	}
	result := make(map[string]int, len(module.unaliased))
	frontier := slices.Clone(module.unaliased)
	for distance := 1; len(frontier) > 0; distance++ {
		var next []string
		for _, key := range frontier {
			if key == module.key {
				continue
			}
			if _, seen := result[key]; seen {
				continue
			}
			result[key] = distance
			if target := r.modules[key]; target != nil {
				next = append(next, target.unaliased...)
			}
		}
		frontier = next
	}
	r.distances[module.key] = result
	return result
}

// assignNames reserves local names on entry and assigns flattened names to all imported
// declarations.
//
// Modules reachable from the entry through unaliased imports keep bare names and reject
// collisions. Other declarations keep their bare name only when no other declaration
// anywhere uses it, and otherwise take their alias as a prefix. Modules are visited in
// byte order of their keys, so the result does not depend on import statement order.
//
// Takes entry (*parsedModule) which owns the target schema.
func (r *importResolver) assignNames(entry *parsedModule) {
	for name := range entry.declared {
		origin := importOrigin{file: entry.key, name: name}
		r.usedNames[name] = origin
		r.originToFlat[origin] = name
	}

	var qualified []pendingQualifiedName
	for _, key := range r.sortedKeys {
		if r.unaliasedReachable[key] {
			r.forEachDeclaration(r.modules[key], func(name string, position schema.Position) {
				r.assignBareName(importOrigin{file: key, name: name}, position)
			})
		}
	}
	for _, key := range r.sortedKeys {
		if r.unaliasedReachable[key] {
			continue
		}
		r.forEachDeclaration(r.modules[key], func(name string, position schema.Position) {
			origin := importOrigin{file: key, name: name}
			if _, taken := r.usedNames[name]; !taken && len(r.declaredBy[name]) == 1 {
				r.usedNames[name] = origin
				r.originToFlat[origin] = name
				return
			}
			qualified = append(qualified, pendingQualifiedName{origin: origin, position: position})
		})
	}
	for _, pending := range qualified {
		r.assignQualifiedName(pending.origin, pending.position)
	}
}

// forEachDeclaration calls visit for every top-level declaration in module.
//
// Takes module (*parsedModule) which supplies the declarations.
// Takes visit (func(string, schema.Position)) which receives each name and position.
func (*importResolver) forEachDeclaration(module *parsedModule, visit func(name string, position schema.Position)) {
	if module == nil {
		return
	}
	for index := range module.schema.Enums {
		visit(module.schema.Enums[index].Name, module.schema.Enums[index].Position)
	}
	for index := range module.schema.Structs {
		visit(module.schema.Structs[index].Name, module.schema.Structs[index].Position)
	}
	for index := range module.schema.Unions {
		visit(module.schema.Unions[index].Name, module.schema.Unions[index].Position)
	}
	for index := range module.schema.Records {
		visit(module.schema.Records[index].Name, module.schema.Records[index].Position)
	}
}

// assignBareName reserves the unqualified name for origin and rejects collisions.
//
// Takes origin (importOrigin) which identifies the declaration.
// Takes position (schema.Position) which locates the declaration for diagnostics.
func (r *importResolver) assignBareName(origin importOrigin, position schema.Position) {
	if _, exists := r.originToFlat[origin]; exists {
		return
	}
	existing, taken := r.usedNames[origin.name]
	if taken && existing != origin {
		r.report(
			schema.CodeImportNameCollision,
			position,
			fmt.Sprintf("imported type %q from %s collides with %q from %s", origin.name, schema.QuotedPreview(origin.file), existing.name, schema.QuotedPreview(existing.file)),
		)
		return
	}
	r.usedNames[origin.name] = origin
	r.originToFlat[origin] = origin.name
}

// assignQualifiedName reserves an alias-prefixed name for origin and rejects collisions.
//
// Takes origin (importOrigin) which identifies the declaration.
// Takes position (schema.Position) which locates the declaration for diagnostics.
func (r *importResolver) assignQualifiedName(origin importOrigin, position schema.Position) {
	if _, exists := r.originToFlat[origin]; exists {
		return
	}
	prefix := modulePathPrefix(origin.file)
	if alias, ok := r.preferredAlias[origin.file]; ok {
		prefix = exportedAliasPrefix(alias)
	}
	candidate := prefix + "_" + origin.name
	if existing, taken := r.usedNames[candidate]; taken && existing != origin {
		r.report(
			schema.CodeImportNameCollision,
			position,
			fmt.Sprintf("aliased imported type %q from %s collides with %q from %s", candidate, schema.QuotedPreview(origin.file), existing.name, schema.QuotedPreview(existing.file)),
		)
		return
	}
	r.usedNames[candidate] = origin
	r.originToFlat[origin] = candidate
}

// resolveVisible looks up bare name in module and the modules it reaches through
// unaliased imports.
//
// A local declaration wins. Otherwise the declaration with the fewest unaliased edges
// wins, and two declarations at that distance make the name ambiguous.
//
// Takes module (*parsedModule) which provides the lexical scope.
// Takes name (string) which names the referenced type.
//
// Returns visibleLookup which describes the chosen declaration or the ambiguity.
func (r *importResolver) resolveVisible(module *parsedModule, name string) visibleLookup {
	if module == nil {
		return visibleLookup{}
	}
	if module.declared[name] {
		return visibleLookup{
			origin:    importOrigin{file: module.key, name: name},
			conflict:  importOrigin{},
			found:     true,
			ambiguous: false,
		}
	}
	distances := r.unaliasedDistances(module)
	var result visibleLookup
	best := -1
	for _, key := range r.declaredBy[name] {
		distance, reachable := distances[key]
		if !reachable {
			continue
		}
		origin := importOrigin{file: key, name: name}
		switch {
		case best < 0 || distance < best:
			best = distance
			result = visibleLookup{origin: origin, conflict: importOrigin{}, found: true, ambiguous: false}
		case distance == best && !result.ambiguous:
			result = visibleLookup{origin: result.origin, conflict: origin, found: false, ambiguous: true}
		}
	}
	return result
}

// rewriteModuleTypes resolves qualified and bare type references in module to flat names.
//
// Takes module (*parsedModule) which contains the declarations to rewrite.
func (r *importResolver) rewriteModuleTypes(module *parsedModule) {
	if module == nil {
		return
	}
	for index := range module.schema.Structs {
		fields := module.schema.Structs[index].Fields
		for fieldIndex := range fields {
			r.rewriteTypeExpression(module, &fields[fieldIndex].Type)
		}
	}
	for index := range module.schema.Unions {
		variants := module.schema.Unions[index].Variants
		for variantIndex := range variants {
			r.rewriteTypeExpression(module, variants[variantIndex].Payload)
		}
	}
	for index := range module.schema.Records {
		fields := module.schema.Records[index].Fields
		for fieldIndex := range fields {
			r.rewriteTypeExpression(module, &fields[fieldIndex].Type)
		}
	}
}

// rewriteTypeExpression recursively rewrites named type references in expression.
//
// Takes module (*parsedModule) which provides the alias and bare lookup scope.
// Takes expression (*schema.TypeExpression) which is updated in place.
func (r *importResolver) rewriteTypeExpression(module *parsedModule, expression *schema.TypeExpression) {
	if expression == nil {
		return
	}
	switch expression.Kind {
	case schema.TypeArray, schema.TypeSlice:
		r.rewriteTypeExpression(module, expression.Element)
	case schema.TypeMap:
		r.rewriteTypeExpression(module, expression.Key)
		r.rewriteTypeExpression(module, expression.Value)
	case schema.TypeNamed:
		r.rewriteNamedType(module, expression)
	default:
	}
}

// rewriteNamedType rewrites one named or qualified TypeExpression to its flattened name.
//
// Takes module (*parsedModule) which provides the lexical scope.
// Takes expression (*schema.TypeExpression) which is updated in place.
func (r *importResolver) rewriteNamedType(module *parsedModule, expression *schema.TypeExpression) {
	scope := module
	if expression.Qualifier != "" {
		targetPath, ok := module.aliases[expression.Qualifier]
		if !ok {
			r.report(
				schema.CodeUnresolvedImport,
				expression.Position,
				fmt.Sprintf("unknown import alias %q in type %s", expression.Qualifier, schema.QuotedPreview(expression.String())),
			)
			return
		}
		scope = r.modules[targetPath]
	}

	lookup := r.resolveVisible(scope, expression.Name)
	switch {
	case lookup.ambiguous:
		r.report(
			schema.CodeImportNameCollision,
			expression.Position,
			fmt.Sprintf(
				"type %s is ambiguous: both %s and %s declare it",
				schema.QuotedPreview(expression.String()),
				schema.QuotedPreview(lookup.origin.file),
				schema.QuotedPreview(lookup.conflict.file),
			),
		)
	case !lookup.found && expression.Qualifier != "":
		r.report(
			schema.CodeUnresolvedImport,
			expression.Position,
			fmt.Sprintf("imported schema %s does not declare type %q", schema.QuotedPreview(scope.key), expression.Name),
		)
	case !lookup.found:
		r.report(
			schema.CodeUnresolvedImport,
			expression.Position,
			fmt.Sprintf("type %q is not declared in %s or its unaliased imports", expression.Name, schema.QuotedPreview(module.key)),
		)
	default:
		if flatName, assigned := r.originToFlat[lookup.origin]; assigned {
			expression.Qualifier = ""
			expression.Name = flatName
		}
	}
}

// flattenInto appends all imported declarations with their assigned names into
// entry.schema.
//
// Takes entry (*parsedModule) which receives the merged declarations.
func (r *importResolver) flattenInto(entry *parsedModule) {
	for _, key := range r.sortedKeys {
		r.appendModuleDeclarations(entry.schema, r.modules[key])
	}
}

// appendModuleDeclarations copies renamed declarations from module into target.
//
// Takes target (*schema.Schema) which receives the flattened declarations.
// Takes module (*parsedModule) which supplies the imported declarations.
func (r *importResolver) appendModuleDeclarations(target *schema.Schema, module *parsedModule) {
	for index := range module.schema.Enums {
		enumDeclaration := module.schema.Enums[index]
		enumDeclaration.Name = r.flatName(module.key, enumDeclaration.Name)
		target.Enums = append(target.Enums, enumDeclaration)
	}
	for index := range module.schema.Structs {
		structDeclaration := module.schema.Structs[index]
		structDeclaration.Name = r.flatName(module.key, structDeclaration.Name)
		target.Structs = append(target.Structs, structDeclaration)
	}
	for index := range module.schema.Unions {
		unionDeclaration := module.schema.Unions[index]
		unionDeclaration.Name = r.flatName(module.key, unionDeclaration.Name)
		target.Unions = append(target.Unions, unionDeclaration)
	}
	for index := range module.schema.Records {
		recordDeclaration := module.schema.Records[index]
		recordDeclaration.Name = r.flatName(module.key, recordDeclaration.Name)
		recordDeclaration.IsRoot = false
		recordDeclaration.Since = 0
		target.Records = append(target.Records, recordDeclaration)
	}
}

// flatName returns the flattened name assigned to name in module file.
//
// Takes file (string) which names the declaring module.
// Takes name (string) which names the declaration in file.
//
// Returns string which is the assigned name, or name when none was assigned.
func (r *importResolver) flatName(file, name string) string {
	if assigned, ok := r.originToFlat[importOrigin{file: file, name: name}]; ok {
		return assigned
	}
	return name
}

// parseImports parses zero or more import directives between schema and emit/type.
//
// Takes file (*parsedFile) which receives the parsed imports and trivia.
func (p *parser) parseImports(ctx context.Context, file *parsedFile) {
	for p.current.kind == tokenIdentifier && p.current.literal == keywordImport && !p.limitExceeded && !p.lexer.halted {
		leading := p.takeLeading()
		startPosition := p.current.position
		p.advance(ctx)
		p.hoistLeading(&leading)

		alias := ""
		if p.current.kind == tokenIdentifier {
			alias = p.current.literal
			p.advance(ctx)
			p.hoistLeading(&leading)
		}

		if p.current.kind != tokenString {
			p.addSyntaxError(p.current.position, fmt.Sprintf("expected quoted import path, got %s", describeToken(p.current)))
			p.skipLine(ctx, startPosition.Line)
			continue
		}
		importPath := p.current.literal
		endLine := p.current.position.Line
		p.advance(ctx)
		inline := p.takeInlineComment(endLine)
		p.expectHeaderEndOfLine(ctx, endLine)

		index := len(file.schema.Imports)
		file.schema.Imports = append(file.schema.Imports, schema.ImportDeclaration{
			Alias:    alias,
			Path:     importPath,
			Position: startPosition,
		})
		file.imports = append(file.imports, importTrivia{
			inline:  inline,
			leading: leading,
			index:   index,
		})
	}
}

// handleUnexpectedDeclarationToken diagnoses misplaced emit/import directives or
// unexpected tokens at top-level declaration position and recovers.
//
// Takes file (*parsedFile) which holds header state for duplicate-emit reporting.
func (p *parser) handleUnexpectedDeclarationToken(ctx context.Context, file *parsedFile) {
	if p.current.kind == tokenIdentifier && p.current.literal == keywordEmit {
		if file.schema.Emit != nil {
			p.addSyntaxError(p.current.position, "duplicate emit block")
		} else {
			p.addSyntaxError(p.current.position, "emit block must appear before type declarations")
		}
		p.skipEmitBlock(ctx)
		return
	}
	if p.current.kind == tokenIdentifier && p.current.literal == keywordImport {
		p.addSyntaxError(p.current.position, "import statement must appear before emit and type declarations")
		p.skipLine(ctx, p.current.position.Line)
		return
	}
	p.addSyntaxError(p.current.position, fmt.Sprintf("expected declaration, got %s", describeToken(p.current)))
	p.skipToDeclaration(ctx)
}

// skipLine advances past tokens remaining on line for error recovery.
//
// Takes line (int) which selects the line to skip.
func (p *parser) skipLine(ctx context.Context, line int) {
	for p.current.kind != tokenEOF && p.current.position.Line == line && !p.lexer.halted {
		p.advance(ctx)
	}
}

// ValidateImportPath checks that rawPath is a clean, relative, slash-separated path and
// returns it.
//
// Import paths are always resolved from the import root, not from the importing file. A
// valid path is valid UTF-8, does not start with a slash, has no empty, "." or ".."
// segments, and contains no control characters or any of \ : < > " | ? *.
//
// Takes rawPath (string) which supplies the declared import path.
//
// Returns string which contains the clean relative path on success.
// Returns bool which reports whether rawPath is valid.
func ValidateImportPath(rawPath string) (string, bool) {
	if rawPath == "" || strings.HasPrefix(rawPath, "/") || !utf8.ValidString(rawPath) ||
		strings.ContainsAny(rawPath, forbiddenImportPathCharacters) {
		return "", false
	}
	for index := range len(rawPath) {
		character := rawPath[index]
		if character < asciiControlLimit || character == asciiDelete {
			return "", false
		}
	}
	for segment := range strings.SplitSeq(rawPath, "/") {
		if segment == "" || segment == "." || segment == ".." {
			return "", false
		}
	}
	return rawPath, true
}

// resolveSchemaImports resolves and flattens any imports or qualified type names in root.
//
// Takes filename (string) which identifies the entry schema file.
// Takes root (*schema.Schema) which is updated in place with flattened imported types.
// Takes sourceBytes (int) which counts the entry schema source size.
// Takes options (ParseOptions) which supplies the loader and resource budgets.
//
// Returns error which reports import diagnostics, resource limits or cancellation.
func resolveSchemaImports(
	ctx context.Context,
	filename string,
	root *schema.Schema,
	sourceBytes int,
	options ParseOptions,
) error {
	if len(root.Imports) == 0 && !schemaHasQualifiedType(root) {
		return nil
	}

	entry := newParsedModule(entryKey(filename), root)
	resolver := &importResolver{
		modules:            map[string]*parsedModule{entry.key: entry},
		activeSet:          map[string]bool{entry.key: true},
		failed:             make(map[string]bool),
		usedNames:          make(map[string]importOrigin),
		originToFlat:       make(map[importOrigin]string),
		preferredAlias:     make(map[string]string),
		unaliasedReachable: make(map[string]bool),
		declaredBy:         make(map[string][]string),
		distances:          make(map[string]map[string]int),
		activeStack:        []string{entry.key},
		sortedKeys:         nil,
		diagnostics:        nil,
		options:            options,
		importedFiles:      0,
		totalBytes:         sourceBytes,
		totalDeclarations:  countSchemaDeclarations(root),
		totalFields:        countSchemaFields(root),
		limitExceeded:      false,
	}

	if err := resolver.loadEdges(ctx, entry, 0); err != nil {
		return err
	}
	if len(resolver.diagnostics) == 0 {
		resolver.indexModules(entry)
		resolver.markUnaliasedReachable(entry)
		resolver.assignNames(entry)
	}
	if len(resolver.diagnostics) == 0 {
		resolver.rewriteModuleTypes(entry)
		for _, key := range resolver.sortedKeys {
			resolver.rewriteModuleTypes(resolver.modules[key])
		}
	}
	if len(resolver.diagnostics) == 0 {
		resolver.flattenInto(entry)
		return nil
	}
	cause := ErrSyntax
	if resolver.limitExceeded {
		cause = ErrLimitExceeded
	}
	return &ParseError{
		Cause:       cause,
		Diagnostics: schema.LimitDiagnostics(resolver.diagnostics, options.MaxDiagnostics),
	}
}

// entryKey derives the module key of the entry schema from its filename.
//
// Leading "./" segments are removed. A filename that is still not a valid import path,
// such as an absolute path, uses entryModuleKey, which no import path can name.
//
// Takes filename (string) which identifies the entry schema file.
//
// Returns string which is the entry module key.
func entryKey(filename string) string {
	trimmed := filename
	for strings.HasPrefix(trimmed, currentDirectoryPrefix) {
		trimmed = strings.TrimPrefix(trimmed, currentDirectoryPrefix)
	}
	if cleanPath, ok := ValidateImportPath(trimmed); ok {
		return cleanPath
	}
	return entryModuleKey
}

// newParsedModule indexes the direct declarations of one parsed schema.
//
// Takes key (string) which uniquely identifies the module.
// Takes parsed (*schema.Schema) which supplies the module's declarations.
//
// Returns *parsedModule which holds the indexed module metadata.
func newParsedModule(key string, parsed *schema.Schema) *parsedModule {
	declared := make(map[string]bool, countSchemaDeclarations(parsed))
	for index := range parsed.Enums {
		declared[parsed.Enums[index].Name] = true
	}
	for index := range parsed.Structs {
		declared[parsed.Structs[index].Name] = true
	}
	for index := range parsed.Unions {
		declared[parsed.Unions[index].Name] = true
	}
	for index := range parsed.Records {
		declared[parsed.Records[index].Name] = true
	}
	return &parsedModule{
		schema:    parsed,
		aliases:   make(map[string]string),
		declared:  declared,
		unaliased: nil,
		key:       key,
	}
}

// formatCycle formats a cycle diagnostic chain ending at target.
//
// Takes stack ([]string) which lists the active import stack.
// Takes target (string) which names the repeated module path.
//
// Returns string which formats the cycle from target back to target.
func formatCycle(stack []string, target string) string {
	start := max(slices.Index(stack, target), 0)
	return strings.Join(slices.Concat(stack[start:], []string{target}), " -> ")
}

// exportedAliasPrefix capitalises the first letter of an import alias for disambiguation.
//
// Takes alias (string) which supplies the declared import alias.
//
// Returns string which starts with an uppercase letter.
func exportedAliasPrefix(alias string) string {
	first, size := utf8.DecodeRuneInString(alias)
	return string(unicode.ToUpper(first)) + alias[size:]
}

// modulePathPrefix derives a prefix from a module path for a schema that was never
// imported under an alias.
//
// The file extension is dropped and the ASCII letters and digits of each path part are
// joined with a capital at the start of every part, so "common/span.pwk" gives
// "CommonSpan".
//
// Takes key (string) which is the module path.
//
// Returns string which starts with an uppercase ASCII letter.
func modulePathPrefix(key string) string {
	base := strings.TrimSuffix(key, path.Ext(key))
	var builder strings.Builder
	startOfPart := true
	for index := range len(base) {
		character := base[index]
		switch {
		case character >= 'a' && character <= 'z':
			if startOfPart {
				character -= 'a' - 'A'
			}
		case character >= 'A' && character <= 'Z', character >= '0' && character <= '9':
		default:
			startOfPart = true
			continue
		}
		startOfPart = false
		builder.WriteByte(character)
	}
	prefix := builder.String()
	if prefix == "" || prefix[0] < 'A' || prefix[0] > 'Z' {
		return fallbackPrefix + prefix
	}
	return prefix
}

// schemaHasQualifiedType reports whether any type expression in parsed uses an import
// alias.
//
// Takes parsed (*schema.Schema) which supplies the declarations to inspect.
//
// Returns bool which is true if at least one qualified type reference appears.
func schemaHasQualifiedType(parsed *schema.Schema) bool {
	return structsHaveQualifiedType(parsed.Structs) ||
		unionsHaveQualifiedType(parsed.Unions) ||
		recordsHaveQualifiedType(parsed.Records)
}

// structsHaveQualifiedType reports whether any struct field uses a qualified type.
//
// Takes declarations ([]schema.StructDeclaration) which lists the structs to inspect.
//
// Returns bool which is true when any field references an import alias.
func structsHaveQualifiedType(declarations []schema.StructDeclaration) bool {
	for index := range declarations {
		for fieldIndex := range declarations[index].Fields {
			if typeExpressionHasQualifier(&declarations[index].Fields[fieldIndex].Type) {
				return true
			}
		}
	}
	return false
}

// unionsHaveQualifiedType reports whether any union variant uses a qualified type.
//
// Takes declarations ([]schema.UnionDeclaration) which lists the unions to inspect.
//
// Returns bool which is true when any variant payload references an import alias.
func unionsHaveQualifiedType(declarations []schema.UnionDeclaration) bool {
	for index := range declarations {
		for variantIndex := range declarations[index].Variants {
			if typeExpressionHasQualifier(declarations[index].Variants[variantIndex].Payload) {
				return true
			}
		}
	}
	return false
}

// recordsHaveQualifiedType reports whether any record field uses a qualified type.
//
// Takes declarations ([]schema.RecordDeclaration) which lists the records to inspect.
//
// Returns bool which is true when any field references an import alias.
func recordsHaveQualifiedType(declarations []schema.RecordDeclaration) bool {
	for index := range declarations {
		for fieldIndex := range declarations[index].Fields {
			if typeExpressionHasQualifier(&declarations[index].Fields[fieldIndex].Type) {
				return true
			}
		}
	}
	return false
}

// typeExpressionHasQualifier reports whether expression or any nested type uses a
// qualifier.
//
// Takes expression (*schema.TypeExpression) which supplies the type tree to inspect.
//
// Returns bool which is true when a non-empty Qualifier is present.
func typeExpressionHasQualifier(expression *schema.TypeExpression) bool {
	if expression == nil {
		return false
	}
	switch expression.Kind {
	case schema.TypeNamed:
		return expression.Qualifier != ""
	case schema.TypeArray, schema.TypeSlice:
		return typeExpressionHasQualifier(expression.Element)
	case schema.TypeMap:
		return typeExpressionHasQualifier(expression.Key) || typeExpressionHasQualifier(expression.Value)
	default:
		return false
	}
}

// countSchemaDeclarations returns the total top-level declarations in parsed.
//
// Takes parsed (*schema.Schema) which supplies the declarations.
//
// Returns int which counts enums, structs, unions and records.
func countSchemaDeclarations(parsed *schema.Schema) int {
	return len(parsed.Enums) + len(parsed.Structs) + len(parsed.Unions) + len(parsed.Records)
}

// countSchemaFields returns the total body items across all declarations in parsed.
//
// Takes parsed (*schema.Schema) which supplies the declarations.
//
// Returns int which counts enum values, struct fields, union variants and record fields.
func countSchemaFields(parsed *schema.Schema) int {
	total := 0
	for index := range parsed.Enums {
		total += len(parsed.Enums[index].Values)
	}
	for index := range parsed.Structs {
		total += len(parsed.Structs[index].Fields)
	}
	for index := range parsed.Unions {
		total += len(parsed.Unions[index].Variants)
	}
	for index := range parsed.Records {
		total += len(parsed.Records[index].Fields)
	}
	return total
}
