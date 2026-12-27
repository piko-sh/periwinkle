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

//rocq:generator map[string]int generateDistanceFrontier inputs=all
//rocq:generator *schema.TypeExpression generateImportedType inputs=all
//rocq:generator *schema.Schema generateImportSchema inputs=all
package parser

import (
	"context"
	"io"

	"piko.sh/periwinkle/internal/schema"
)

func generateDistanceFrontier(key string, include bool) map[string]int {
	seen := make(map[string]int)
	if include {
		seen[key] = 1
	}
	return seen
}

func generateImportedType(name, alias string, mode uint8) *schema.TypeExpression {
	named := &schema.TypeExpression{Kind: schema.TypeNamed, Name: name, Qualifier: alias}
	switch mode % 6 {
	case 0:
		return nil
	case 1:
		return &schema.TypeExpression{Kind: schema.TypeMap, Key: named, Value: &schema.TypeExpression{Kind: schema.TypeString}}
	case 2:
		return &schema.TypeExpression{Kind: schema.TypeArray, Element: named}
	case 3:
		return &schema.TypeExpression{Kind: schema.TypeSlice, Element: named}
	case 4:
		return &schema.TypeExpression{Kind: schema.TypeMap, Key: &schema.TypeExpression{Kind: schema.TypeString}, Value: named}
	default:
		return named
	}
}

func generateImportSchema(mode uint8, alias string) *schema.Schema {
	parsed := &schema.Schema{}
	if mode&1 != 0 {
		parsed.Enums = []schema.EnumDeclaration{{Name: "E", Values: []schema.EnumValue{{Name: "One"}, {Name: "Two"}}}}
	}
	if mode&2 != 0 {
		parsed.Structs = []schema.StructDeclaration{{Name: "S", Fields: []schema.StructField{{Name: "Value", Type: schema.TypeExpression{Kind: schema.TypeNamed, Name: "E", Qualifier: alias}}}}}
	}
	if mode&4 != 0 {
		parsed.Unions = []schema.UnionDeclaration{{Name: "U", Variants: []schema.UnionVariant{{Name: "None"}, {Name: "One", Payload: generateImportedType("S", alias, mode)}}}}
	}
	if mode&8 != 0 {
		parsed.Records = []schema.RecordDeclaration{{Name: "R", IsRoot: true, Since: 2, Fields: []schema.FieldDeclaration{{Name: "Value", Type: schema.TypeExpression{Kind: schema.TypeNamed, Name: "U", Qualifier: alias}}}}}
	}
	if mode&16 != 0 {
		parsed.Imports = []schema.ImportDeclaration{{Path: "dep.pwk", Alias: alias}}
	}
	return parsed
}

//rocq:generator *parsedModule generateParsedImport inputs=all
func generateParsedImport(mode uint8, alias string) *parsedModule {
	if mode&128 != 0 {
		return nil
	}
	module := newParsedModule("root.pwk", generateImportSchema(mode, alias))
	if module.aliases == nil {
		module.aliases = make(map[string]string)
	}
	if alias != "" {
		module.aliases[alias] = "dep.pwk"
	}
	if mode&32 != 0 {
		module.unaliased = []string{"dep.pwk", "leaf.pwk"}
	}
	module.height = int(mode % 8)
	return module
}

//rocq:generator *importResolver generateImportResolver inputs=all
func generateImportResolver(mode uint8, limit uint8) *importResolver {
	entry := generateParsedImport(mode&127, "dep")
	loader := &importBudgetFixture{files: map[string][]byte{"dep.pwk": []byte("package p\nschema child\n")}}
	if limit&8 != 0 {
		loader.err = io.ErrUnexpectedEOF
	}
	options := ParseOptions{ImportLoader: loader, MaxDiagnostics: 1 + int(limit%8), MaxDeclarations: 1 + int(limit%12), MaxFields: 1 + int(limit%12)}
	resolver := newImportResolver(entry, 0, options.normalised())
	resolver.modules["dep.pwk"] = newParsedModule("dep.pwk", generateImportSchema(15, ""))
	resolver.modules["leaf.pwk"] = newParsedModule("leaf.pwk", generateImportSchema(mode&15, ""))
	if mode&64 != 0 {
		resolver.preferredAlias["dep.pwk"] = "dep"
	}
	if mode&128 != 0 {
		resolver.reportLimit(schema.Position{}, "previous limit")
	}
	if limit&16 != 0 {
		for range resolver.options.MaxDiagnostics + 1 {
			resolver.report(schema.CodeInvalidImportPath, schema.Position{}, "prior diagnostic")
		}
	}
	resolver.indexModules(entry)
	return &resolver
}

//rocq:generator *parser generateImportParser inputs=all
func generateImportParser(source []byte, mode uint8) *parser {
	heads := []string{"", "import \"dep.pwk\"\n", "import d \"dep.pwk\"\n", "import \"dep.pwk\" // comment\nimport bad\n"}
	data := append([]byte(heads[int(mode)%len(heads)]), source[:min(len(source), 256)]...)
	options := ParseOptions{MaxTokens: 64, MaxDiagnostics: 4}.normalised()
	lexer := newLexer("main.pwk", data, options)
	ctx := context.Background()
	return &parser{lexer: lexer, current: lexer.nextToken(ctx), peek: lexer.nextToken(ctx), options: options}
}

//rocq:generator *parsedFile generateImportFile inputs=all
func generateImportFile(mode uint8) *parsedFile {
	return &parsedFile{schema: generateImportSchema(mode, "")}
}
