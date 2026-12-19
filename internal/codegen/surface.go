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

package codegen

import (
	"fmt"

	"piko.sh/periwinkle/internal/schema"
)

// AccessorSet selects optional families of view accessors.
type AccessorSet uint8

const (
	// AccessorPinned selects Pinned string accessors. Safe builds copy the text.
	AccessorPinned AccessorSet = 1 << iota

	// AccessorBytes selects the borrowed Bytes string accessors.
	AccessorBytes

	// AccessorReference selects the exported raw string and blob reference accessors.
	AccessorReference

	// AccessorIter selects the iter.Seq and iter.Seq2 accessors on slices and maps.
	AccessorIter

	// AccessorCounts enables record and vector counts on root views.
	AccessorCounts

	// AccessorsAll selects every optional accessor family.
	AccessorsAll = AccessorPinned | AccessorBytes | AccessorReference | AccessorIter | AccessorCounts
)

// DecodeMode selects how much owned decoding code is generated.
type DecodeMode uint8

const (
	// DecodeModeDefault uses the schema's emit block or falls back to DecodeModeFull.
	DecodeModeDefault DecodeMode = iota

	// DecodeModeNone omits Decode, DecodeInto and the reusable decoder.
	DecodeModeNone

	// DecodeModeRoot emits root Decode, DecodeInto and Decoder without child decoders.
	DecodeModeRoot

	// DecodeModeFull emits root and child decoders.
	DecodeModeFull
)

// SurfaceMask marks which surface options were explicitly set by the caller so they
// override any defaults declared in the schema's emit block.
type SurfaceMask uint16

const (
	// SurfaceEncoder marks OmitEncoder as explicitly configured.
	SurfaceEncoder SurfaceMask = 1 << iota

	// SurfaceBuilder marks OmitBuilder as explicitly configured.
	SurfaceBuilder

	// SurfaceViews marks OmitViews as explicitly configured.
	SurfaceViews

	// SurfaceDecode marks OmitDecode or DecodeMode as explicitly configured.
	SurfaceDecode

	// SurfacePartialViews marks OmitPartialViews as explicitly configured.
	SurfacePartialViews

	// SurfaceTrustedView marks OmitTrustedView as explicitly configured.
	SurfaceTrustedView

	// SurfaceAccessors marks OmitAccessors as explicitly configured.
	SurfaceAccessors

	// SurfaceSaltedIdentity marks OmitSaltedIdentity as explicitly configured.
	SurfaceSaltedIdentity

	// SurfaceVerifyOnEncode marks OmitVerifyOnEncode as explicitly configured.
	SurfaceVerifyOnEncode
)

// emitSurface selects the parts of the generated API that an emitter writes.
//
// The zero value selects the full API.
type emitSurface struct {
	// omitAccessors lists the optional accessor families left out of the public API.
	omitAccessors AccessorSet

	// decodeMode selects full, root-only or omitted owned decoding.
	decodeMode DecodeMode

	// omitPartialViews leaves out section and directory views.
	omitPartialViews bool

	// omitTrustedView leaves out TrustedView and Open<Root>Trusted.
	omitTrustedView bool

	// omitEncoder leaves out the encoder, its entry points and the builder.
	omitEncoder bool

	// omitBuilder leaves out the arena builder while keeping the encoder.
	omitBuilder bool

	// omitViews leaves out all views, their openers and decoders.
	omitViews bool

	// omitSaltedIdentity leaves out Identity, *WithIdentity and embedded AST literals.
	omitSaltedIdentity bool

	// omitVerifyOnEncode leaves out encoder-side verification under Limits.
	omitVerifyOnEncode bool

	// verifyOnEncodeDefault verifies encoded frames with DefaultVerifyLimits when no
	// explicit Limits are passed.
	verifyOnEncodeDefault bool
}

// views reports whether the emitter writes verified views and the Open entry points.
//
// Returns bool which is true unless views were omitted.
func (s emitSurface) views() bool {
	return !s.omitViews
}

// decode reports whether the emitter writes root decoders.
//
// Returns bool which is true when views are written and decoding was not omitted.
func (s emitSurface) decode() bool {
	return !s.omitViews && s.decodeMode != DecodeModeNone
}

// childDecode reports whether the emitter writes child Decode methods and detached cycle
// fill helpers.
//
// Returns bool which is true when full decoding is enabled.
func (s emitSurface) childDecode() bool {
	return s.decode() && s.decodeMode != DecodeModeRoot
}

// partialViews reports whether to generate section, directory and partial views.
//
// Returns bool which is true when views are written and partial views were not omitted.
func (s emitSurface) partialViews() bool {
	return !s.omitViews && !s.omitPartialViews
}

// trustedViews reports whether to generate TrustedView and Open<Root>Trusted.
//
// Returns bool which is true when views are written and trusted views were not omitted.
func (s emitSurface) trustedViews() bool {
	return !s.omitViews && !s.omitTrustedView
}

// encoder reports whether the emitter writes the encoder and its entry points.
//
// Returns bool which is true unless the encoder was omitted.
func (s emitSurface) encoder() bool {
	return !s.omitEncoder
}

// builder reports whether the emitter writes the arena builder.
//
// Returns bool which is true when the encoder is written and the builder was not omitted.
func (s emitSurface) builder() bool {
	return !s.omitEncoder && !s.omitBuilder
}

// saltedIdentity reports whether the emitter writes Identity, *WithIdentity entry points
// and embedded canonical AST literals.
//
// Returns bool which is true unless salted identity was omitted.
func (s emitSurface) saltedIdentity() bool {
	return !s.omitSaltedIdentity
}

// verifyOnEncode reports whether the encoder checks newly encoded frames when
// EncodeOptions.Limits is set.
//
// Returns bool which is true when the encoder is written and encode-time verification was
// not omitted.
func (s emitSurface) verifyOnEncode() bool {
	return !s.omitEncoder && !s.omitVerifyOnEncode
}

// verifier reports whether the emitter writes the frame verifier and Verify entry points.
//
// Returns bool which is true when views or encode-time verification require verification.
func (s emitSurface) verifier() bool {
	return s.views() || !s.omitVerifyOnEncode
}

// accessor reports whether an optional accessor family is part of the public API.
//
// Takes family (AccessorSet) which names one accessor family.
//
// Returns bool which is true when the family was not omitted.
func (s emitSurface) accessor(family AccessorSet) bool {
	return s.omitAccessors&family == 0
}

// accessorName prefixes omitted accessors with pwk so generated code can still call them.
//
// Takes family (AccessorSet) which names the accessor family.
// Takes name (string) which supplies the exported accessor name.
//
// Returns string which is name when the family is public and the unexported name
// otherwise.
func (e *emitter) accessorName(family AccessorSet, name string) string {
	if e.scope.surface.accessor(family) {
		return name
	}
	return "pwk" + name
}

// resolveSurface merges schema emit defaults with explicit options, checks compatibility
// and restores required accessors.
//
// Takes definition (*schema.Schema) which may declare an emit block.
// Takes options (Options) which holds caller-supplied overrides.
// Takes lineage (bool) which reports whether a lineage package is being generated.
//
// Returns emitSurface which holds the effective surface.
// Returns error which wraps ErrIncompatibleOptions when the request cannot be met.
func resolveSurface(definition *schema.Schema, options Options, lineage bool) (emitSurface, error) {
	var emitConfig *schema.EmitConfig
	if definition != nil {
		emitConfig = definition.Emit
	}
	decodeMode, err := resolveDecodeMode(options, emitConfig)
	if err != nil {
		return emitSurface{}, err
	}
	surface := buildEmitSurface(options, emitConfig, decodeMode)
	if err := checkSurfaceCompatibility(surface, options, lineage); err != nil {
		return emitSurface{}, err
	}
	if options.EmitTests {
		surface.omitAccessors = 0
	}
	if options.EmitJSONInspect {
		surface.omitAccessors &^= AccessorBytes | AccessorReference
	}
	if surface.decode() {
		surface.omitAccessors &^= AccessorReference
	}
	return surface, nil
}

// buildEmitSurface merges explicit surface options with schema emit defaults.
//
// Takes options (Options) which holds caller-supplied overrides.
// Takes emitConfig (*schema.EmitConfig) which holds schema emit defaults or is nil.
// Takes decodeMode (DecodeMode) which supplies the resolved decode mode.
//
// Returns emitSurface which holds the merged omission settings before compatibility
// checks.
func buildEmitSurface(options Options, emitConfig *schema.EmitConfig, decodeMode DecodeMode) emitSurface {
	flag := func(mask SurfaceMask, omit, hasDefault, enabled bool) bool {
		return resolveBoolOmit(options.ExplicitSurface&mask != 0, omit, hasDefault, enabled)
	}
	var hasPartial, partial, hasEncoder, encoder, hasBuilder, builder bool
	var hasViews, views, hasIdentity, identity, hasVerify, verify bool
	var verifyOnEncodeDefault bool
	if emitConfig != nil {
		hasPartial, partial = emitConfig.HasPartial, emitConfig.Partial
		hasEncoder, encoder = emitConfig.HasEncoder, emitConfig.Encoder
		hasBuilder, builder = emitConfig.HasBuilder, emitConfig.Builder
		hasViews, views = emitConfig.HasViews, emitConfig.Views
		hasIdentity, identity = emitConfig.HasIdentity, emitConfig.Identity
		hasVerify, verify = emitConfig.HasVerifyOnEncode, emitConfig.VerifyOnEncode
		verifyOnEncodeDefault = emitConfig.HasVerifyOnEncodeDefault && emitConfig.VerifyOnEncodeDefault
	}
	omitPartial := flag(SurfacePartialViews, options.OmitPartialViews, hasPartial, partial)
	omitEncoder := flag(SurfaceEncoder, options.OmitEncoder, hasEncoder, encoder)
	omitVerifyOnEncode := flag(SurfaceVerifyOnEncode, options.OmitVerifyOnEncode, hasVerify, verify)
	if options.OmitEncoder || options.OmitVerifyOnEncode {
		verifyOnEncodeDefault = false
	}
	return emitSurface{
		omitAccessors:         resolveOmitAccessors(options, emitConfig),
		decodeMode:            decodeMode,
		omitPartialViews:      omitPartial,
		omitTrustedView:       resolveTrustedOmit(options, emitConfig, omitPartial),
		omitEncoder:           omitEncoder,
		omitBuilder:           flag(SurfaceBuilder, options.OmitBuilder, hasBuilder, builder),
		omitViews:             flag(SurfaceViews, options.OmitViews, hasViews, views),
		omitSaltedIdentity:    flag(SurfaceSaltedIdentity, options.OmitSaltedIdentity, hasIdentity, identity),
		omitVerifyOnEncode:    omitVerifyOnEncode,
		verifyOnEncodeDefault: verifyOnEncodeDefault,
	}
}

// resolveBoolOmit applies explicit overrides over schema emit defaults for a boolean
// gate.
//
// Takes explicit (bool) which reports whether the caller explicitly configured the gate.
// Takes omitValue (bool) which gives the caller's omit flag.
// Takes hasSchemaDefault (bool) which reports whether the schema declared the gate.
// Takes schemaEnabled (bool) which gives the schema's enabled setting.
//
// Returns bool which is true when the gate should be omitted.
func resolveBoolOmit(explicit, omitValue, hasSchemaDefault, schemaEnabled bool) bool {
	if explicit || omitValue {
		return omitValue
	}
	if hasSchemaDefault {
		return !schemaEnabled
	}
	return false
}

// resolveTrustedOmit resolves TrustedView emission, defaulting to partial views when
// neither the caller nor the schema explicitly configured trusted views.
//
// Takes options (Options) which holds caller-supplied overrides.
// Takes emitConfig (*schema.EmitConfig) which holds schema emit defaults or is nil.
// Takes omitPartial (bool) which gives the resolved partial-views omission state.
//
// Returns bool which is true when TrustedView should be omitted.
func resolveTrustedOmit(options Options, emitConfig *schema.EmitConfig, omitPartial bool) bool {
	if options.ExplicitSurface&SurfaceTrustedView != 0 || options.OmitTrustedView {
		return options.OmitTrustedView
	}
	if emitConfig != nil && emitConfig.HasTrusted {
		return !emitConfig.Trusted
	}
	return omitPartial
}

// resolveDecodeMode resolves the effective decode mode from options and emitConfig.
//
// Takes options (Options) which holds caller-supplied overrides.
// Takes emitConfig (*schema.EmitConfig) which holds schema emit defaults or is nil.
//
// Returns DecodeMode which is DecodeModeNone, DecodeModeRoot or DecodeModeFull.
// Returns error which wraps ErrIncompatibleOptions for an unrecognised mode value.
func resolveDecodeMode(options Options, emitConfig *schema.EmitConfig) (DecodeMode, error) {
	if options.DecodeMode > DecodeModeFull {
		return 0, fmt.Errorf("%w: invalid decode mode %d", ErrIncompatibleOptions, options.DecodeMode)
	}
	if options.ExplicitSurface&SurfaceDecode != 0 {
		if options.OmitDecode {
			return DecodeModeNone, nil
		}
		if options.DecodeMode != DecodeModeDefault {
			return options.DecodeMode, nil
		}
		return DecodeModeFull, nil
	}
	if options.OmitDecode {
		return DecodeModeNone, nil
	}
	if options.DecodeMode != DecodeModeDefault {
		return options.DecodeMode, nil
	}
	if emitConfig != nil && emitConfig.Decode != schema.EmitDecodeDefault {
		return decodeModeFromSchema(emitConfig.Decode), nil
	}
	return DecodeModeFull, nil
}

// decodeModeFromSchema converts a parsed schema emit decode mode into a DecodeMode.
//
// Takes mode (schema.EmitDecodeMode) which supplies the schema setting.
//
// Returns DecodeMode which gives the matching generator decode mode.
func decodeModeFromSchema(mode schema.EmitDecodeMode) DecodeMode {
	switch mode {
	case schema.EmitDecodeNone:
		return DecodeModeNone
	case schema.EmitDecodeRoot:
		return DecodeModeRoot
	default:
		return DecodeModeFull
	}
}

// resolveOmitAccessors resolves the omitted accessor families from options and
// emitConfig.
//
// Takes options (Options) which holds caller-supplied overrides.
// Takes emitConfig (*schema.EmitConfig) which holds schema emit defaults or is nil.
//
// Returns AccessorSet which lists the accessor families to omit.
func resolveOmitAccessors(options Options, emitConfig *schema.EmitConfig) AccessorSet {
	if options.ExplicitSurface&SurfaceAccessors != 0 || options.OmitAccessors != 0 {
		return options.OmitAccessors & AccessorsAll
	}
	if emitConfig != nil && emitConfig.HasAccessors {
		return AccessorsAll &^ AccessorSet(emitConfig.Accessors)
	}
	return 0
}

// checkSurfaceCompatibility rejects surface combinations that cannot satisfy companion
// files or lineages.
//
// Takes surface (emitSurface) which holds the resolved surface.
// Takes options (Options) which selects optional files.
// Takes lineage (bool) which reports whether a lineage package is being generated.
//
// Returns error which wraps ErrIncompatibleOptions when the surface cannot be generated.
func checkSurfaceCompatibility(surface emitSurface, options Options, lineage bool) error {
	if options.EmitTests && (surface.omitEncoder || !surface.builder() || !surface.decode() || !surface.saltedIdentity()) {
		return fmt.Errorf("%w: generated tests need the encoder, the builder, the views, the decoder and salted identity", ErrIncompatibleOptions)
	}
	if err := checkCompanionSurfaceCompatibility(surface, options); err != nil {
		return err
	}
	if surface.verifyOnEncodeDefault && !surface.verifyOnEncode() {
		return fmt.Errorf("%w: verify_on_encode_default requires encoder and verify_on_encode", ErrIncompatibleOptions)
	}
	if lineage && (surface.omitEncoder || !surface.decode() || !surface.saltedIdentity()) {
		return fmt.Errorf("%w: a lineage needs the encoder, the views, the decoder and salted identity", ErrIncompatibleOptions)
	}
	return nil
}

// checkCompanionSurfaceCompatibility checks surface requirements for JSON inspection and
// digest companion files.
//
// Takes surface (emitSurface) which holds the resolved surface.
// Takes options (Options) which selects optional companion files.
//
// Returns error which wraps ErrIncompatibleOptions when companion requirements fail.
func checkCompanionSurfaceCompatibility(surface emitSurface, options Options) error {
	if options.EmitJSONInspect && !surface.views() {
		return fmt.Errorf("%w: JSON inspection needs the views", ErrIncompatibleOptions)
	}
	if options.EmitJSONInspect && !surface.saltedIdentity() {
		return fmt.Errorf("%w: JSON inspection needs salted identity", ErrIncompatibleOptions)
	}
	if options.EmitDigest && surface.views() && !surface.accessor(AccessorBytes) && !options.EmitJSONInspect && !options.EmitTests {
		return fmt.Errorf("%w: digests of views need the bytes accessors", ErrIncompatibleOptions)
	}
	return nil
}

// checkCountAccessorNames rejects count accessors that clash with each other or a root
// field.
//
// Takes definition (*schema.Schema) which holds the records.
// Takes surface (emitSurface) which says whether the count accessors are generated.
//
// Returns error which wraps ErrIncompatibleOptions when two names clash.
func checkCountAccessorNames(definition *schema.Schema, surface emitSurface) error {
	if !surface.views() {
		return nil
	}
	counted, err := collectCountAccessorNames(definition, surface.accessor(AccessorCounts))
	if err != nil {
		return err
	}
	for index := range definition.Records {
		record := &definition.Records[index]
		if !record.IsRoot {
			continue
		}
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			if owner := counted[schema.ExportGoName(field.Name)]; owner != "" {
				return fmt.Errorf("%w: field %q of root %q has the same method name as the count accessor of %q; "+
					"rename the field or leave counts out of the accessors", ErrIncompatibleOptions, field.Name, record.Name, owner)
			}
		}
	}
	return nil
}

// collectCountAccessorNames maps the name of every count accessor to what it counts.
//
// A DAG record always has its <Dag>Count method. The other count accessors exist only
// when the counts family is generated.
//
// Takes definition (*schema.Schema) which holds the records and sections.
// Takes counts (bool) which reports whether the counts family is generated.
//
// Returns map[string]string which maps each method name to its record, or to its record
// and field for a vector.
// Returns error which wraps ErrIncompatibleOptions when two accessors share a name.
func collectCountAccessorNames(definition *schema.Schema, counts bool) (map[string]string, error) {
	counted := make(map[string]string)
	claim := func(name, owner string) error {
		if previous := counted[name]; previous != "" {
			return fmt.Errorf("%w: the count accessors of %q and %q are both named %s; rename one of them "+
				"or leave counts out of the accessors", ErrIncompatibleOptions, previous, owner, name)
		}
		counted[name] = owner
		return nil
	}
	for index := range definition.Records {
		record := &definition.Records[index]
		if !schema.HasRecordCount(record) || (!counts && record.Graph != schema.GraphDAG) {
			continue
		}
		if err := claim(schema.RecordCountName(record.Name), record.Name); err != nil {
			return nil, err
		}
	}
	if !counts {
		return counted, nil
	}
	for index := range definition.Sections {
		section := &definition.Sections[index]
		name, ok := definition.ElementCountName(section)
		if !ok {
			continue
		}
		if err := claim(name, section.OwnerRecord+"."+section.OwnerField); err != nil {
			return nil, err
		}
	}
	return counted, nil
}

// checkRevisionSchema checks a revision's output limits before its count accessor names.
//
// Takes output (*packageOutput) which checks the schema against the output limits.
// Takes definition (*schema.Schema) which is the revision schema.
// Takes surface (emitSurface) which is the generated surface.
//
// Returns error which reports an output limit violation or a count accessor conflict.
func checkRevisionSchema(output *packageOutput, definition *schema.Schema, surface emitSurface) error {
	if err := output.checkSchema(definition); err != nil {
		return err
	}
	return checkCountAccessorNames(definition, surface)
}
