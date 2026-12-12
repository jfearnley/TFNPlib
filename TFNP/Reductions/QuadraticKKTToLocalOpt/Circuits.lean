import TFNP.Reductions.QuadraticKKTToLocalOpt.Certificates
import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Problems.LocalOpt

/-! # Specializing the grid programs to a succinct LocalOpt instance -/

namespace TFNP.QuadraticKKT.GridSearch

open PTime PTime.Encoding PTime.TM PTime.TM.Runtime BooleanCircuit

private noncomputable def asRaw {f : Grid × Bits → Bits}
    (cert : @Certificate (Grid × Bits) (fun _ => Bits) gridVertexEncoding (fun _ => vertexEncoding) f) :
    @Certificate (Grid × Bits) (fun _ => Bits) gridVertexEncoding (fun _ => Raw.encoding) f :=
  (Raw.deserializeBoolList vertexEncoding vertex_encode).comp cert

private def nextPorts (grid : Grid) : ProgramCircuit.Ports :=
  ProgramCircuit.pairPorts (Grid.binaryEncoding.encode grid, grid.axes, grid.axes)

private def costPorts (grid : Grid) : ProgramCircuit.Ports :=
  ProgramCircuit.pairPorts (Grid.binaryEncoding.encode grid, grid.axes, grid.costWidth)

private theorem input_layout (g : Grid) (w : Bits) :
    gridVertexEncoding.encode (g,w) =
      false :: (Grid.binaryEncoding.encode g ++ encodeList encodeBool w) := by
  change constructor 0 (Grid.binaryEncoding.encode g ++ (vertexEncoding.encode w ++ [])) = _
  simp only [constructor, encodeNat_zero, vertex_encode, List.append_nil, List.cons_append, List.nil_append]

private noncomputable def nextCircuit (grid : Grid) : BooleanCircuit :=
  ProgramCircuit.specialize (asRaw moveGridVertex_tm_certificate) (nextPorts grid)

private noncomputable def costCircuit (grid : Grid) : BooleanCircuit :=
  ProgramCircuit.specialize (asRaw readGridCost_tm_certificate) (costPorts grid)

noncomputable def gridInstance (grid : Grid) : LocalOpt.Instance := ⟨nextCircuit grid,costCircuit grid⟩

private theorem nextCircuit_correct (g : Grid) (w : Bits) (width : w.length = g.axes.length) :
    (nextCircuit g).valid = true ∧ (nextCircuit g).inputWidth = g.axes.length ∧
      (nextCircuit g).outputWidth = g.axes.length ∧ (nextCircuit g).eval w = Grid.next (g,w) :=
  ProgramCircuit.specialize_correct (asRaw moveGridVertex_tm_certificate) (nextPorts g)
    g w width (g.next_length w) (input_layout g w)

private theorem costCircuit_correct (g : Grid) (w : Bits) (width : w.length = g.axes.length) :
    (costCircuit g).valid = true ∧ (costCircuit g).inputWidth = g.axes.length ∧
      (costCircuit g).outputWidth = g.costWidth.length ∧ (costCircuit g).eval w = Grid.costBits (g,w) :=
  ProgramCircuit.specialize_correct (asRaw readGridCost_tm_certificate) (costPorts g)
    g w width (g.costBits_length w) (input_layout g w)

theorem gridInstance_valid (g : Grid) : (gridInstance g).valid = true := by
  let w := g.axes.map fun _ => false
  have width : w.length = g.axes.length := List.length_map _
  obtain ⟨nextValid, nextInput, nextOutput, _⟩ := nextCircuit_correct g w width
  obtain ⟨costValid, costInput, _, _⟩ := costCircuit_correct g w width
  simp [gridInstance, LocalOpt.Instance.valid, BooleanCircuit.validSelfMap, nextValid, nextInput,
    nextOutput, costValid, costInput]

theorem gridInstance_stable (g : Grid) (w : Bits) (h : LocalOpt.IsSolution (gridInstance g) (.vertex w)) :
    g.cost (g.decode w) ≤ g.cost (g.decode (Grid.next (g,w))) := by
  have input := (nextCircuit_correct g (g.axes.map fun _ => false) (List.length_map _)).2.1
  have accepted := h
  simp only [LocalOpt.IsSolution, LocalOpt.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
  have width : w.length = g.axes.length := accepted.1.2.trans input
  have n := (nextCircuit_correct g w width).2.2.2
  have c := (costCircuit_correct g w width).2.2.2
  have succ := (costCircuit_correct g (Grid.next (g,w)) (g.next_length w)).2.2.2
  have inequality := accepted.2
  change LocalOpt.unsigned ((costCircuit g).eval w) ≤
    LocalOpt.unsigned ((costCircuit g).eval ((nextCircuit g).eval w)) at inequality
  rw [n, c, succ, g.costBits_value, g.costBits_value] at inequality
  exact inequality

private def joinCircuits (pair : BooleanCircuit × BooleanCircuit) : LocalOpt.Instance := ⟨pair.1,pair.2⟩

ptime_encoding circuitPairEncoding : BooleanCircuit × BooleanCircuit
ptime_compile joinCircuits

noncomputable def gridInstanceCertificate :
    @Certificate Grid (fun _ => LocalOpt.Instance) Grid.binaryEncoding
      (fun _ => LocalOpt.Instance.binaryEncoding) gridInstance := by
  let nextCert := (ProgramCircuit.specializeCertificate (asRaw moveGridVertex_tm_certificate)).comp
    (ProgramCircuit.pairPortsCertificate Grid.binaryEncoding Grid.axes Grid.axes
      gridAxes_tm_certificate gridAxes_tm_certificate)
  let costCert := (ProgramCircuit.specializeCertificate (asRaw readGridCost_tm_certificate)).comp
    (ProgramCircuit.pairPortsCertificate Grid.binaryEncoding Grid.axes Grid.costWidth
      gridAxes_tm_certificate gridCostWidth_tm_certificate)
  let pair : PairInput BooleanCircuit.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical circuitPairEncoding (by
      intro a b
      change constructor 0 (BooleanCircuit.binaryEncoding.encode a ++
        (BooleanCircuit.binaryEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (pair.adapt joinCircuits_tm_certificate).comp (PairCertificate.pair nextCert costCert)

end TFNP.QuadraticKKT.GridSearch
