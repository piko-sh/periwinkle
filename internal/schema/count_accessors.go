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

package schema

// ElementCountName builds the root view method name for counting a slice field's elements
// across a frame.
//
// Only fixed vectors owned by user records qualify. Synthetic map entries have no element
// count method.
//
// Takes section (*ResolvedSection) which is the section to name.
//
// Returns string which is the exported method name, <Record><Field>ElementCount.
// Returns bool which is false for a section that has no such method.
func (s *Schema) ElementCountName(section *ResolvedSection) (string, bool) {
	if section == nil || section.Kind != SectionKindFixedVector || section.OwnerRecord == "" || section.OwnerField == "" {
		return "", false
	}
	owner, ok := s.RecordByName(section.OwnerRecord)
	if !ok || owner.Synthetic {
		return "", false
	}
	return ExportGoName(section.OwnerRecord) + ExportGoName(section.OwnerField) + "ElementCount", true
}

// RecordCountName builds the name of the method that counts records of one type.
//
// Takes recordName (string) which names the record type.
//
// Returns string which is the exported method name, <Record>Count.
func RecordCountName(recordName string) string {
	return ExportGoName(recordName) + "Count"
}

// HasRecordCount reports whether a record qualifies for a <Record>Count method.
//
// Synthetic map entries have no count method. Neither do roots outside cycles because a
// frame for such a root holds exactly one instance.
//
// HasRecordCount panics if record is nil.
//
// Takes record (*RecordDeclaration) which must point to a record declaration.
//
// Returns bool which reports whether root views can expose the method.
func HasRecordCount(record *RecordDeclaration) bool {
	return !record.Synthetic && (!record.IsRoot || record.InCyclicSCC)
}
