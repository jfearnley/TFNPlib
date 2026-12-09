import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Problems.Leaf
import TFNP.Reductions.TuckerToLeaf.NeighborProgram

/-! # Synthesize the two Leaf circuits for Tucker's parity graph -/

namespace TFNP.Tucker

open PTime PTime.Encoding PTime.TM ProgramCircuit

private noncomputable def rawNeighborCertificate :
    @Certificate (Instance × Bits) (fun _ => Bits) graphNeighborInputEncoding
      (fun _ => Raw.encoding) graphNeighborWires :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp graphNeighborWires_tm_certificate

attribute [local irreducible] rawNeighborCertificate

private def graphPorts (x : Instance) : Ports :=
  pairPorts (Instance.binaryEncoding.encode x, faceWirePorts x, graphWireOutputs x)

private noncomputable def combinedNeighbors (x : Instance) : BooleanCircuit :=
  specialize rawNeighborCertificate (graphPorts x)

def splitNeighborCircuit (input : Instance × BooleanCircuit) : Leaf.Instance :=
  let (x, circuit) := input
  let width := (faceWirePorts x).length
  ⟨{circuit with outputs := circuit.outputs.take width}, {circuit with outputs := circuit.outputs.drop width}⟩

noncomputable def buildLeaf (x : Instance) : Leaf.Instance := splitNeighborCircuit (x, combinedNeighbors x)

private theorem combinedNeighbors_correct (x : Instance) (bits : Bits) (width : bits.length = (faceWirePorts x).length) :
    (combinedNeighbors x).valid = true ∧
      (combinedNeighbors x).inputWidth = (faceWirePorts x).length ∧
      (combinedNeighbors x).outputWidth = (graphWireOutputs x).length ∧
      (combinedNeighbors x).eval bits = graphNeighborWires (x, bits) := by
  have stream : graphNeighborInputEncoding.encode (x, bits) = (graphPorts x).header ++ encodeList encodeBool bits := by
    change constructor 0 (Instance.binaryEncoding.encode x ++ (vertexEncoding.encode bits ++ [])) = _
    simp only [constructor, encodeNat_zero, graphPorts, pairPorts, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  exact specialize_correct rawNeighborCertificate (graphPorts x) x bits width
    (graphNeighborWires_length x bits width) stream

theorem buildLeaf_evaluate (x : Instance) (bits : Bits) (width : bits.length = (faceWirePorts x).length) :
    (buildLeaf x).first.eval bits = graphNeighbor (x, bits, 0) ∧
      (buildLeaf x).second.eval bits = graphNeighbor (x, bits, 1) := by
  have correct := (combinedNeighbors_correct x bits width).2.2.2
  rw [graphNeighborWires_eq] at correct
  constructor
  · change ((combinedNeighbors x).outputs.take (faceWirePorts x).length).map _ = _
    rw [List.map_take]
    change ((combinedNeighbors x).eval bits).take (faceWirePorts x).length = _
    rw [correct, List.take_left' (graphNeighbor_length x bits 0 width)]
  · change ((combinedNeighbors x).outputs.drop (faceWirePorts x).length).map _ = _
    rw [List.map_drop]
    change ((combinedNeighbors x).eval bits).drop (faceWirePorts x).length = _
    rw [correct, List.drop_left' (graphNeighbor_length x bits 0 width)]

theorem buildLeaf_selfMaps (x : Instance) :
    (buildLeaf x).first.validSelfMap = true ∧ (buildLeaf x).second.validSelfMap = true ∧
      (buildLeaf x).first.inputWidth = (faceWirePorts x).length ∧
      (buildLeaf x).second.inputWidth = (faceWirePorts x).length := by
  let bits := (faceWirePorts x).map fun _ => false
  obtain ⟨valid, inWidth, outWidth, _⟩ := combinedNeighbors_correct x bits (List.length_map _)
  have outLength : (combinedNeighbors x).outputs.length = (faceWirePorts x).length + (faceWirePorts x).length := by
    simpa only [BooleanCircuit.outputWidth, graphWireOutputs, List.length_append] using outWidth
  have restrictValid (outputs : List Nat) (subset : outputs ⊆ (combinedNeighbors x).outputs)
      (width : outputs.length = (faceWirePorts x).length) :
      ({combinedNeighbors x with outputs := outputs} : BooleanCircuit).validSelfMap = true := by
    have checked := Bool.and_eq_true_iff.mp valid
    have selection : outputs.all (fun wire => decide (wire < (combinedNeighbors x).gates.length)) = true :=
      List.all_eq_true.mpr (fun a ha => List.all_eq_true.mp checked.2 a (subset ha))
    change ((BooleanCircuit.validGates (combinedNeighbors x).inputWidth 0 (combinedNeighbors x).gates &&
      outputs.all (fun wire => decide (wire < (combinedNeighbors x).gates.length))) &&
      (combinedNeighbors x).inputWidth == outputs.length) = true
    simp only [checked.1, selection, Bool.true_and]
    exact beq_iff_eq.mpr (inWidth.trans width.symm)
  refine ⟨restrictValid _ (fun _ h => List.mem_of_mem_take h) ?_,
    restrictValid _ (fun _ h => List.mem_of_mem_drop h) ?_, inWidth, inWidth⟩
  · simp [List.length_take, outLength]
  · simp [List.length_drop, outLength]

private def graphLists (x : Instance) (p q : Bits) : Bool :=
  graphNeighbor (x, p, 0) == q || graphNeighbor (x, p, 1) == q

private def graphAdjacent (x : Instance) (p q : Bits) : Bool :=
  !(p == q) && graphLists x p q && graphLists x q p

def mutualGraphNeighbors (input : Instance × Bits) : List Bits :=
  let (x, bits) := input
  let first := graphNeighbor (x, bits, 0)
  let second := graphNeighbor (x, bits, 1)
  (if graphAdjacent x bits first then [first] else []) ++
    (if graphAdjacent x bits second && !(first == second) then [second] else [])

theorem candidates_nonempty_of_degree (x : Instance) (bits : Bits)
    (degree : (mutualGraphNeighbors (x, bits)).length = 1) : graphCandidates (x, bits) ≠ [] := by
  intro empty
  simp [mutualGraphNeighbors, graphNeighbor, empty, graphAdjacent] at degree

theorem buildLeaf_neighbors (x : Instance) (bits : Bits) (width : bits.length = (faceWirePorts x).length) :
    (buildLeaf x).neighbors bits = mutualGraphNeighbors (x, bits) := by
  obtain ⟨first, second⟩ := buildLeaf_evaluate x bits width
  have f := buildLeaf_evaluate x (graphNeighbor (x, bits, 0)) (graphNeighbor_length x bits 0 width)
  have s := buildLeaf_evaluate x (graphNeighbor (x, bits, 1)) (graphNeighbor_length x bits 1 width)
  simp only [Leaf.Instance.neighbors, Leaf.Instance.adjacent, Leaf.Instance.lists, first, second,
    f.1, f.2, s.1, s.2, mutualGraphNeighbors, graphAdjacent, graphLists]
  rfl

theorem buildLeaf_zero (x : Instance) : (buildLeaf x).first.zero = encodeFace (x, startFace x.bounds) := by
  have width := (buildLeaf_selfMaps x).2.2.1
  simp only [BooleanCircuit.zero, encodeFace_start, List.map_const']
  rw [← BooleanCircuit.inputWidth, width]

theorem buildLeaf_valid_iff (x : Instance) : (buildLeaf x).valid = true ↔
    (mutualGraphNeighbors (x, encodeFace (x, startFace x.bounds))).length = 1 := by
  obtain ⟨firstOK, secondOK, firstWidth, secondWidth⟩ := buildLeaf_selfMaps x
  have neighbors := buildLeaf_neighbors x _ (encodeFace_length x (startFace x.bounds))
  simp only [Leaf.Instance.valid, firstOK, secondOK, firstWidth, secondWidth, beq_self_eq_true, Bool.true_and,
    buildLeaf_zero, neighbors, beq_iff_eq]

ptime_encoding splitNeighborInputEncoding : Instance × BooleanCircuit
ptime_compile_compact splitNeighborCircuit

noncomputable def buildLeafCertificate :
    @Certificate Instance (fun _ => Leaf.Instance) Instance.binaryEncoding
      (fun _ => Leaf.Instance.binaryEncoding) buildLeaf := by
  let ports := pairPortsCertificate Instance.binaryEncoding faceWirePorts graphWireOutputs faceWirePorts_tm_certificate
    graphWireOutputs_tm_certificate
  let circuit := (specializeCertificate rawNeighborCertificate).comp ports
  let pair : PairInput Instance.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical splitNeighborInputEncoding (by
      intro x c
      change constructor 0 (Instance.binaryEncoding.encode x ++ (BooleanCircuit.binaryEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (pair.adapt splitNeighborCircuit_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity Instance.binaryEncoding) circuit)

end TFNP.Tucker
