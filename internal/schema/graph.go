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

import (
	"context"
	"fmt"
	"slices"
	"strings"
)

// componentPriority caches a component's minimum section ID while it is ready.
type componentPriority struct {
	// index identifies the component.
	index int

	// section stores the lowest section ID among component members.
	section uint16

	// root gives the component priority when it contains the schema root.
	root bool
}

// before reports whether item takes priority over other.
//
// Takes other (componentPriority) which supplies the competing priority.
//
// Returns bool which reports whether the receiver has higher priority.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-SCC
//rocq:ensures self.root != other.root ==> result == self.root claim=P-SCHEMA-SCC
//rocq:ensures self.root == other.root && self.section != other.section ==> result == (self.section < other.section) claim=P-SCHEMA-SCC
//rocq:ensures self.root == other.root && self.section == other.section ==> result == (self.index < other.index) claim=P-SCHEMA-SCC
func (item componentPriority) before(other componentPriority) bool {
	return componentPriorityLess(item.root, item.section, item.index, other.root, other.section, other.index)
}

// componentHeap keeps the next component to verify at the front.
type componentHeap []componentPriority

// push adds a component that has no remaining predecessors.
//
// Takes definition (*Schema) which supplies the schema.
// Takes index (int) which identifies the ready component.
func (h *componentHeap) push(definition *Schema, index int) {
	item := componentPriority{index: index, section: minimumSCCSectionID(definition, index), root: sccContainsRoot(definition, index)}
	items := append(*h, item)
	child := len(items) - 1
	for child > 0 {
		parent := (child - 1) / 2
		if !item.before(items[parent]) {
			break
		}
		items[child] = items[parent]
		child = parent
	}
	items[child] = item
	*h = items
}

// pop removes the next ready component from a non-empty heap.
//
// Returns int which identifies the highest-priority ready component.
func (h *componentHeap) pop() int {
	items := *h
	index := items[0].index
	last := items[len(items)-1]
	items = items[:len(items)-1]
	if len(items) > 0 {
		parent := 0
		for parent < len(items)/2 {
			child := parent*2 + 1
			if child+1 < len(items) && items[child+1].before(items[child]) {
				child++
			}
			if !items[child].before(last) {
				break
			}
			items[parent] = items[child]
			parent = child
		}
		items[parent] = last
	}
	*h = items
	return index
}

// rankHeap keeps the lowest breadth-first rank at the front.
type rankHeap []int

// push adds a rank.
//
// Takes rank (int) which is the breadth-first rank of a ready record.
func (h *rankHeap) push(rank int) {
	items := append(*h, rank)
	child := len(items) - 1
	for child > 0 {
		parent := (child - 1) / 2
		if items[parent] <= rank {
			break
		}
		items[child] = items[parent]
		child = parent
	}
	items[child] = rank
	*h = items
}

// pop removes the lowest rank from a non-empty heap.
//
// Returns int which is the lowest rank.
func (h *rankHeap) pop() int {
	items := *h
	lowest := items[0]
	last := items[len(items)-1]
	items = items[:len(items)-1]
	if len(items) > 0 {
		parent := 0
		for parent < len(items)/2 {
			child := parent*2 + 1
			if child+1 < len(items) && items[child+1] < items[child] {
				child++
			}
			if items[child] >= last {
				break
			}
			items[parent] = items[child]
			parent = child
		}
		items[parent] = last
	}
	*h = items
	return lowest
}

// tarjanFrame tracks iterative DFS traversal state for one record node.
type tarjanFrame struct {
	// node identifies the record being visited.
	node int

	// edgeIndex selects the next outgoing reference to inspect.
	edgeIndex int
}

// sccEdge uniquely identifies a directed condensation edge between two distinct SCCs.
type sccEdge struct {
	// source identifies the originating component.
	source int

	// destination identifies the referenced component.
	destination int
}

// tarjanState holds working arrays for iterative Tarjan SCC decomposition.
type tarjanState struct {
	// edges lists outgoing record references by source index.
	edges [][]int

	// indices stores discovery numbers or negative entries for unseen records.
	indices []int

	// lowlink tracks the earliest reachable discovery number on the active stack.
	lowlink []int

	// onStack marks records on the active traversal stack.
	onStack []bool

	// stack holds records whose components have yet to close.
	stack []int

	// frames tracks the depth-first traversal without recursion.
	frames []tarjanFrame

	// rawSCCs collects the record indices in each completed component.
	rawSCCs [][]int

	// nextIndex supplies the next discovery number.
	nextIndex int
}

// newTarjanState allocates a Tarjan SCC solver for edges.
//
// Takes edges ([][]int) which lists outgoing references by record index.
//
// Returns *tarjanState which holds the traversal state and references the supplied edges.
func newTarjanState(edges [][]int) *tarjanState {
	nodeCount := len(edges)
	indices := make([]int, nodeCount)
	for index := range indices {
		indices[index] = -1
	}
	return &tarjanState{
		edges:     edges,
		indices:   indices,
		lowlink:   make([]int, nodeCount),
		onStack:   make([]bool, nodeCount),
		stack:     make([]int, 0, nodeCount),
		frames:    make([]tarjanFrame, 0, nodeCount),
		rawSCCs:   make([][]int, 0, nodeCount),
		nextIndex: 0,
	}
}

// run decomposes all nodes into strongly connected components iteratively.
//
// Returns [][]int which lists the members of each strongly connected component.
func (t *tarjanState) run() [][]int {
	for node := range len(t.edges) {
		if t.indices[node] == -1 {
			t.visitComponent(node)
		}
	}
	return t.rawSCCs
}

// visitComponent runs iterative Tarjan DFS starting at start.
//
// Takes start (int) which selects the first record to visit.
func (t *tarjanState) visitComponent(start int) {
	t.enterNode(start)
	for len(t.frames) > 0 {
		t.stepFrame()
	}
}

// enterNode pushes node onto both the DFS call stack and Tarjan component stack.
//
// Takes node (int) which selects the graph vertex.
func (t *tarjanState) enterNode(node int) {
	t.indices[node] = t.nextIndex
	t.lowlink[node] = t.nextIndex
	t.nextIndex++
	t.onStack[node] = true
	t.stack = append(t.stack, node)
	t.frames = append(t.frames, tarjanFrame{node: node, edgeIndex: 0})
}

// stepFrame advances one edge or finishes the top DFS frame.
func (t *tarjanState) stepFrame() {
	topIndex := len(t.frames) - 1
	node := t.frames[topIndex].node
	edgeIndex := t.frames[topIndex].edgeIndex

	if edgeIndex < len(t.edges[node]) {
		target := t.edges[node][edgeIndex]
		t.frames[topIndex].edgeIndex++
		if t.indices[target] == -1 {
			t.enterNode(target)
			return
		}
		if t.onStack[target] && t.indices[target] < t.lowlink[node] {
			t.lowlink[node] = t.indices[target]
		}
		return
	}

	t.frames = t.frames[:topIndex]
	if topIndex > 0 {
		parent := t.frames[topIndex-1].node
		if t.lowlink[node] < t.lowlink[parent] {
			t.lowlink[parent] = t.lowlink[node]
		}
	}
	if t.lowlink[node] == t.indices[node] {
		t.popSCC(node)
	}
}

// popSCC pops one complete strongly connected component rooted at root.
//
// Takes root (int) which identifies the record closing the component.
func (t *tarjanState) popSCC(root int) {
	component := make([]int, 0, 1)
	for {
		top := len(t.stack) - 1
		member := t.stack[top]
		t.stack = t.stack[:top]
		t.onStack[member] = false
		component = append(component, member)
		if member == root {
			break
		}
	}
	slices.Sort(component)
	t.rawSCCs = append(t.rawSCCs, component)
}

// resolveSCCs runs Tarjan SCC decomposition, validates @tree/@dag/@shared cycle rules,
// and computes deterministic TopologicalRecordOrder and TopologicalVerifyOrder.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
// Returns error which reports cancellation and its cause.
func resolveSCCs(ctx context.Context, definition *Schema) ([]Diagnostic, error) {
	nodeCount := len(definition.Records)
	if nodeCount == 0 {
		return nil, nil
	}

	edges := buildRecordReferenceGraph(definition)
	rawSCCs := newTarjanState(edges).run()

	definition.SCCs = make([]StronglyConnectedComponent, len(rawSCCs))
	walk := newGraphWalk(definition)
	var diagnostics []Diagnostic
	for sccID, members := range rawSCCs {
		if err := context.Cause(ctx); err != nil {
			return nil, err
		}
		component, sccDiagnostics := classifySCC(definition, sccID, members, edges)
		definition.SCCs[sccID] = component
		diagnostics = append(diagnostics, sccDiagnostics...)
		if component.IsCyclic && len(sccDiagnostics) == 0 {
			problems, err := walkComponent(ctx, walk, &component)
			if err != nil {
				return nil, err
			}
			diagnostics = append(diagnostics, problems...)
		}
		if definition.diagnosticsExceeded(diagnostics) {
			return diagnostics, nil
		}
	}

	diagnostics = append(diagnostics, checkExternalSCCBypasses(definition, edges)...)
	buildTopologicalVerificationOrder(definition, edges)

	return diagnostics, nil
}

// walkComponent validates the owned paths of one recursive component.
//
// Takes walk (*graphWalk) which carries the schema-wide budget between components.
// Takes component (*StronglyConnectedComponent) which supplies the component to check.
//
// Returns []Diagnostic which holds the finding, if any.
// Returns error which reports cancellation and its cause.
func walkComponent(ctx context.Context, walk *graphWalk, component *StronglyConnectedComponent) ([]Diagnostic, error) {
	problem, ok := validateGraphWalks(ctx, walk, component)
	if ok {
		return nil, nil
	}
	if err := context.Cause(ctx); err != nil {
		return nil, err
	}
	return []Diagnostic{problem}, nil
}

// buildRecordReferenceGraph builds deduplicated outgoing record reference edges.
//
// Deprecated fields keep their edges to preserve recursive groups and verification order
// across compatible revisions. Walks and writers skip those fields themselves.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns [][]int which groups distinct target indices by referring record.
func buildRecordReferenceGraph(definition *Schema) [][]int {
	edges := make([][]int, len(definition.Records))
	seen := make(map[int]struct{})
	for recordIndex := range definition.Records {
		record := &definition.Records[recordIndex]
		clear(seen)
		for fieldIndex := range record.Fields {
			field := &record.Fields[fieldIndex]
			for target := range definition.FieldTargetRecords(field) {
				if _, exists := seen[target]; !exists {
					seen[target] = struct{}{}
					edges[recordIndex] = append(edges[recordIndex], target)
				}
			}
		}
	}
	return edges
}

// classifySCC populates StronglyConnectedComponent and validates P040, P041, P042, and
// P045 for one SCC.
//
// Takes definition (*Schema) which supplies the schema.
// Takes sccID (int) which identifies the component.
// Takes members ([]int) which lists the records belonging to the component.
// Takes edges ([][]int) which lists outgoing references by record index.
//
// Returns StronglyConnectedComponent which describes membership and ownership of the
// component.
// Returns []Diagnostic which lists the layout errors found during resolution.
func classifySCC(definition *Schema, sccID int, members []int, edges [][]int) (StronglyConnectedComponent, []Diagnostic) {
	isCyclic := len(members) > 1 || hasSelfEdge(edges, members[0])
	for _, member := range members {
		definition.Records[member].SCCIndex = sccID
		definition.Records[member].InCyclicSCC = isCyclic
	}

	if !isCyclic {
		return classifyAcyclicSCC(definition, sccID, members)
	}
	return classifyCyclicSCC(definition, sccID, members, edges)
}

// classifyAcyclicSCC classifies a singleton non-cyclic SCC and checks P045.
//
// Takes definition (*Schema) which supplies the schema.
// Takes sccID (int) which identifies the component.
// Takes members ([]int) which lists the records belonging to the component.
//
// Returns StronglyConnectedComponent which describes membership and ownership of the
// component.
// Returns []Diagnostic which lists the layout errors found during resolution.
func classifyAcyclicSCC(definition *Schema, sccID int, members []int) (StronglyConnectedComponent, []Diagnostic) {
	member := members[0]
	record := &definition.Records[member]
	var diagnostics []Diagnostic
	if record.Graph == GraphTree || record.Graph == GraphDAG {
		diagnostics = append(diagnostics, newErrorDiagnostic(
			CodeNonRecursiveGraphAttribute,
			record.Position,
			fmt.Sprintf("record %q has %s annotation but does not participate in a cycle", record.Name, record.Graph.String()),
		))
	}
	return StronglyConnectedComponent{
		Members:       members,
		Intermediates: nil,
		ID:            sccID,
		AnchorRecord:  member,
		AnchorGraph:   record.Graph,
		IsCyclic:      false,
	}, diagnostics
}

// classifyCyclicSCC identifies the primary anchor and checks P040, P041, and P042.
//
// Takes definition (*Schema) which supplies the schema.
// Takes sccID (int) which identifies the component.
// Takes members ([]int) which lists the records belonging to the component.
// Takes edges ([][]int) which lists outgoing references by record index.
//
// Returns StronglyConnectedComponent which describes membership and ownership of the
// component.
// Returns []Diagnostic which lists the layout errors found during resolution.
func classifyCyclicSCC(definition *Schema, sccID int, members []int, edges [][]int) (StronglyConnectedComponent, []Diagnostic) {
	var anchors []int
	for _, member := range members {
		graph := definition.Records[member].Graph
		if graph == GraphTree || graph == GraphDAG {
			anchors = append(anchors, member)
		}
	}

	var diagnostics []Diagnostic
	if len(anchors) == 0 {
		diagnostics = append(diagnostics, newErrorDiagnostic(
			CodeUnannotatedCycle,
			definition.Records[members[0]].Position,
			fmt.Sprintf("cyclic record SCC [%s] requires a @tree or @dag anchor", formatRecordNames(definition, members)),
		))
		return StronglyConnectedComponent{
			Members:       members,
			Intermediates: slices.Clone(members[1:]),
			ID:            sccID,
			AnchorRecord:  members[0],
			AnchorGraph:   definition.Records[members[0]].Graph,
			IsCyclic:      true,
		}, diagnostics
	}

	if len(anchors) > 1 {
		diagnostics = append(diagnostics, newErrorDiagnostic(
			CodeMultipleAnchors,
			definition.Records[anchors[1]].Position,
			fmt.Sprintf("cyclic record SCC [%s] has multiple @tree/@dag anchors [%s]", formatRecordNames(definition, members), formatRecordNames(definition, anchors)),
		))
	}

	anchor := anchors[0]
	anchorGraph := definition.Records[anchor].Graph
	intermediates := orderOwnersFirst(definition, orderSCCIntermediates(anchor, members, edges), edges)

	definition.Records[anchor].IsSCCAnchor = true
	for _, intermediate := range intermediates {
		definition.Records[intermediate].IsSCCIntermediate = true
		if anchorGraph == GraphTree && definition.Records[intermediate].Graph == GraphShared && !definition.diagnosticsExceeded(diagnostics) {
			diagnostics = append(diagnostics, newErrorDiagnostic(
				CodeSharedInTreeSCC,
				definition.Records[intermediate].Position,
				fmt.Sprintf("@shared record %q cannot close @tree cycle anchored at %q; annotate anchor @dag", definition.Records[intermediate].Name, definition.Records[anchor].Name),
			))
		}
	}

	return StronglyConnectedComponent{
		Members:       members,
		Intermediates: intermediates,
		ID:            sccID,
		AnchorRecord:  anchor,
		AnchorGraph:   anchorGraph,
		IsCyclic:      true,
	}, diagnostics
}

// orderSCCIntermediates visits non-anchor members in breadth-first order.
//
// Takes anchor (int) which identifies the starting record.
// Takes members ([]int) which lists the records belonging to the component.
// Takes edges ([][]int) which lists outgoing references by record index.
//
// Returns []int which lists non-anchor members in breadth-first order.
func orderSCCIntermediates(anchor int, members []int, edges [][]int) []int {
	if len(members) <= 1 {
		return nil
	}
	inSCC := make(map[int]struct{}, len(members))
	for _, member := range members {
		inSCC[member] = struct{}{}
	}

	visited := make(map[int]bool, len(members))
	visited[anchor] = true
	queue := []int{anchor}
	ordered := make([]int, 0, len(members)-1)

	for head := 0; head < len(queue); head++ {
		current := queue[head]
		for _, target := range edges[current] {
			if _, ok := inSCC[target]; !ok || visited[target] {
				continue
			}
			visited[target] = true
			queue = append(queue, target)
			ordered = append(ordered, target)
		}
	}

	for _, member := range members {
		if !visited[member] {
			ordered = append(ordered, member)
		}
	}
	return ordered
}

// orderOwnersFirst places each owner before the records it owns, preserving breadth-first
// order where ownership permits.
//
// The encoder and verifier must know all records in a table before processing its
// references. The graph walk numbers the anchor and @shared records separately. Excluding
// references to those vertices leaves an acyclic ownership graph in a valid component.
//
// Takes definition (*Schema) which supplies the records.
// Takes intermediates ([]int) which lists the non-anchor members in breadth-first order.
// Takes edges ([][]int) which lists outgoing references by record index.
//
// Returns []int which lists the same records with owners before the records they own.
func orderOwnersFirst(definition *Schema, intermediates []int, edges [][]int) []int {
	if len(intermediates) <= 1 {
		return intermediates
	}
	rank := make(map[int]int, len(intermediates))
	for position, record := range intermediates {
		rank[record] = position
	}
	claims := ownedClaimRanks(definition, intermediates, edges, rank)
	inDegree := make([]int, len(intermediates))
	for _, targets := range claims {
		for _, target := range targets {
			inDegree[target]++
		}
	}
	ready := make(rankHeap, 0, len(intermediates))
	for position, degree := range inDegree {
		if degree == 0 {
			ready.push(position)
		}
	}
	return appendUnplaced(intermediates, placeOwnersFirst(intermediates, claims, inDegree, ready))
}

// placeOwnersFirst selects the lowest-ranked record whose owners have all been placed.
//
// Takes intermediates ([]int) which lists the records by breadth-first rank.
// Takes claims ([][]int) which lists the owned ranks of each intermediate.
// Takes inDegree ([]int) which counts the owners of each rank not yet placed.
// Takes ready (rankHeap) which holds the ranks with no owner left to place.
//
// Returns []int which lists the placed records in order.
func placeOwnersFirst(intermediates []int, claims [][]int, inDegree []int, ready rankHeap) []int {
	ordered := make([]int, 0, len(intermediates))
	for len(ready) > 0 {
		position := ready.pop()
		ordered = append(ordered, intermediates[position])
		for _, target := range claims[position] {
			if inDegree[target]--; inDegree[target] == 0 {
				ready.push(target)
			}
		}
	}
	return ordered
}

// appendUnplaced appends intermediates blocked by an ownership cycle in breadth-first
// order for diagnostics.
//
// Takes intermediates ([]int) which lists the records by breadth-first rank.
// Takes ordered ([]int) which lists the placed records.
//
// Returns []int which lists every intermediate once.
func appendUnplaced(intermediates, ordered []int) []int {
	if len(ordered) == len(intermediates) {
		return ordered
	}
	placed := make(map[int]bool, len(ordered))
	for _, record := range ordered {
		placed[record] = true
	}
	for _, record := range intermediates {
		if !placed[record] {
			ordered = append(ordered, record)
		}
	}
	return ordered
}

// ownedClaimRanks lists the breadth-first ranks of the records each intermediate owns.
// The graph walk numbers @shared records separately.
//
// Takes definition (*Schema) which supplies the records.
// Takes intermediates ([]int) which lists the non-anchor members in breadth-first order.
// Takes edges ([][]int) which lists outgoing references by record index.
// Takes rank (map[int]int) which maps each intermediate to its breadth-first rank.
//
// Returns [][]int which holds the owned ranks of each intermediate.
func ownedClaimRanks(definition *Schema, intermediates []int, edges [][]int, rank map[int]int) [][]int {
	claims := make([][]int, len(intermediates))
	for position, source := range intermediates {
		for _, target := range edges[source] {
			targetRank, member := rank[target]
			if member && target != source && definition.Records[target].Graph != GraphShared {
				claims[position] = append(claims[position], targetRank)
			}
		}
	}
	return claims
}

// checkExternalSCCBypasses emits P043 when an external record directly references an
// owned intermediate inside a cyclic SCC instead of going through its anchor.
//
// Takes definition (*Schema) which supplies the schema.
// Takes edges ([][]int) which lists outgoing references by record index.
//
// Returns []Diagnostic which lists the layout errors found during resolution.
func checkExternalSCCBypasses(definition *Schema, edges [][]int) []Diagnostic {
	var diagnostics []Diagnostic
	for source := range edges {
		sourceSCC := definition.Records[source].SCCIndex
		for _, destination := range edges[source] {
			destinationRecord := &definition.Records[destination]
			if !destinationRecord.IsSCCIntermediate || destinationRecord.SCCIndex == sourceSCC {
				continue
			}
			component := &definition.SCCs[destinationRecord.SCCIndex]
			if component.AnchorGraph == GraphDAG && destinationRecord.Graph == GraphShared {
				continue
			}
			diagnostics = append(diagnostics, newErrorDiagnostic(
				CodeExternalSCCBypass,
				definition.Records[source].Position,
				fmt.Sprintf(
					"record %q bypasses %s anchor %q to reference SCC intermediate %q",
					definition.Records[source].Name,
					component.AnchorGraph.String(),
					definition.Records[component.AnchorRecord].Name,
					destinationRecord.Name,
				),
			))
			if definition.diagnosticsExceeded(diagnostics) {
				return diagnostics
			}
		}
	}
	return diagnostics
}

// buildTopologicalVerificationOrder places parent components before their children.
//
// Takes definition (*Schema) which supplies the schema.
// Takes edges ([][]int) which lists outgoing references by record index.
func buildTopologicalVerificationOrder(definition *Schema, edges [][]int) {
	sccCount := len(definition.SCCs)
	sccAdjacency, inDegree := buildSCCCondensation(definition, edges, sccCount)
	orderedSCCs := kahnSortSCCs(definition, sccAdjacency, inDegree)

	ownedVectors := collectOwnedVectorsByRecord(definition)
	recordOrder := make([]int, 0, len(definition.Records))
	verifyOrder := make([]uint16, 0, len(definition.Sections))

	for _, sccID := range orderedSCCs {
		component := &definition.SCCs[sccID]
		recordOrder = append(recordOrder, component.AnchorRecord)
		verifyOrder = appendRecordAndVectors(definition, component.AnchorRecord, ownedVectors, verifyOrder)
		for _, intermediate := range component.Intermediates {
			recordOrder = append(recordOrder, intermediate)
			verifyOrder = appendRecordAndVectors(definition, intermediate, ownedVectors, verifyOrder)
		}
	}

	definition.TopologicalRecordOrder = recordOrder
	definition.TopologicalVerifyOrder = verifyOrder
}

// buildSCCCondensation constructs the DAG between distinct SCCs and their in-degrees.
//
// Takes definition (*Schema) which supplies the schema.
// Takes edges ([][]int) which lists outgoing references by record index.
// Takes sccCount (int) which gives the number of components.
//
// Returns [][]int which groups outgoing edges by component.
// Returns []int which counts incoming edges for each component.
func buildSCCCondensation(definition *Schema, edges [][]int, sccCount int) ([][]int, []int) {
	sccAdjacency := make([][]int, sccCount)
	inDegree := make([]int, sccCount)
	seenEdge := make(map[sccEdge]struct{})

	for source := range edges {
		sourceSCC := definition.Records[source].SCCIndex
		for _, destination := range edges[source] {
			destinationSCC := definition.Records[destination].SCCIndex
			if sourceSCC == destinationSCC {
				continue
			}
			key := sccEdge{source: sourceSCC, destination: destinationSCC}
			if _, exists := seenEdge[key]; exists {
				continue
			}
			seenEdge[key] = struct{}{}
			sccAdjacency[sourceSCC] = append(sccAdjacency[sourceSCC], destinationSCC)
			inDegree[destinationSCC]++
		}
	}
	return sccAdjacency, inDegree
}

// kahnSortSCCs orders ready components by root priority, section ID and component ID.
//
// Takes definition (*Schema) which supplies the schema.
// Takes sccAdjacency ([][]int) which lists outgoing edges between components.
// Takes inDegree ([]int) which counts incoming component edges and is consumed by the
// sort.
//
// Returns []int which lists components in verification order.
func kahnSortSCCs(definition *Schema, sccAdjacency [][]int, inDegree []int) []int {
	ready := make(componentHeap, 0, len(definition.SCCs))
	for index, degree := range inDegree {
		if degree == 0 {
			ready.push(definition, index)
		}
	}
	ordered := make([]int, 0, len(definition.SCCs))
	for len(ready) > 0 {
		index := ready.pop()
		ordered = append(ordered, index)
		for _, next := range sccAdjacency[index] {
			inDegree[next]--
			if inDegree[next] == 0 {
				ready.push(definition, next)
			}
		}
	}
	return ordered
}

// sccContainsRoot reports whether a component contains any root record.
//
// Takes definition (*Schema) which supplies the schema.
// Takes sccID (int) which identifies the component.
//
// Returns bool which reports whether the component includes a root record.
func sccContainsRoot(definition *Schema, sccID int) bool {
	for _, member := range definition.SCCs[sccID].Members {
		if definition.Records[member].IsRoot {
			return true
		}
	}
	return false
}

// minimumSCCSectionID returns the smallest SectionID among members of sccID.
//
// Takes definition (*Schema) which supplies the schema.
// Takes sccID (int) which identifies the component.
//
// Returns uint16 which gives the lowest section ID or the reserved maximum for an empty
// component.
func minimumSCCSectionID(definition *Schema, sccID int) uint16 {
	members := definition.SCCs[sccID].Members
	if len(members) == 0 {
		return SectionIDReservedMax
	}
	lowest := definition.Records[members[0]].SectionID
	for _, member := range members[1:] {
		lowest = min(lowest, definition.Records[member].SectionID)
	}
	return lowest
}

// collectOwnedVectorsByRecord groups vector section IDs by owner record index.
//
// Takes definition (*Schema) which supplies the schema.
//
// Returns [][]uint16 which lists vector IDs for each record index.
func collectOwnedVectorsByRecord(definition *Schema) [][]uint16 {
	owned := make([][]uint16, len(definition.Records))
	for index := range definition.Sections {
		section := &definition.Sections[index]
		if section.Kind != SectionKindFixedVector {
			continue
		}
		if recordIndex, ok := definition.recordIndex[section.OwnerRecord]; ok {
			owned[recordIndex] = append(owned[recordIndex], section.SectionID)
		}
	}
	return owned
}

// appendRecordAndVectors appends the record section ID followed by its vector IDs.
//
// Takes definition (*Schema) which supplies the schema.
// Takes recordIndex (int) which selects the record in the schema.
// Takes ownedVectors ([][]uint16) which groups vector IDs by owning record.
// Takes result ([]uint16) which holds the section IDs already selected.
//
// Returns []uint16 which contains the previous IDs followed by the record and its
// vectors.
func appendRecordAndVectors(definition *Schema, recordIndex int, ownedVectors [][]uint16, result []uint16) []uint16 {
	result = append(result, definition.Records[recordIndex].SectionID)
	result = append(result, ownedVectors[recordIndex]...)
	return result
}

// hasSelfEdge reports whether node has a direct edge to itself in edges.
//
// Takes edges ([][]int) which lists outgoing references by record index.
// Takes node (int) which selects the graph vertex.
//
// Returns bool which reports whether a vertex directly references itself.
func hasSelfEdge(edges [][]int, node int) bool {
	return slices.Contains(edges[node], node)
}

// formatRecordNames joins the names of the given record indices with commas.
//
// Takes definition (*Schema) which supplies the schema.
// Takes indices ([]int) which selects the records to name.
//
// Returns string which lists the selected names for diagnostics.
func formatRecordNames(definition *Schema, indices []int) string {
	names := make([]string, len(indices))
	for index, recordIndex := range indices {
		names[index] = definition.Records[recordIndex].Name
	}
	return strings.Join(names, ", ")
}

// componentPriorityLess defines the strict total order over ready condensation
// components: root-bearing components first, then lowest section ID, then component
// index.
//
// Takes itemRoot (bool) which reports whether the first component holds a root.
// Takes itemSection (uint16) which is the first component's minimum section ID.
// Takes itemIndex (int) which is the first component's identifier.
// Takes otherRoot (bool) which reports whether the second component holds a root.
// Takes otherSection (uint16) which is the second component's minimum section ID.
// Takes otherIndex (int) which is the second component's identifier.
//
// Returns bool which is true when the first component precedes the second.
//
//rocq:inline claim=P-PERF-INLINE
//rocq:allocates 0 claim=P-PERF-ZEROALLOC
//rocq:nopanic claim=P-SCHEMA-SCC
//rocq:ensures itemRoot != otherRoot ==> result == itemRoot claim=P-SCHEMA-SCC
//rocq:ensures itemRoot == otherRoot && itemSection != otherSection ==> result == (itemSection < otherSection) claim=P-SCHEMA-SCC
//rocq:ensures itemRoot == otherRoot && itemSection == otherSection ==> result == (itemIndex < otherIndex) claim=P-SCHEMA-SCC
//rocq:proof rocq/proofs/schema/componentPriorityBefore.v#componentPriorityBefore_contract
func componentPriorityLess(
	itemRoot bool,
	itemSection uint16,
	itemIndex int,
	otherRoot bool,
	otherSection uint16,
	otherIndex int,
) bool {
	if itemRoot != otherRoot {
		return itemRoot
	}
	if itemSection != otherSection {
		return itemSection < otherSection
	}
	return itemIndex < otherIndex
}
