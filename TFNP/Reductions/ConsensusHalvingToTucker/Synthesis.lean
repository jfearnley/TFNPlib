import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.ConsensusHalvingToTucker.Color

/-! # Synthesize the Boolean labeling circuit for the consensus mesh -/

namespace TFNP.ConsensusHalving

open PTime PTime.Encoding PTime.TM ProgramCircuit
open LinearSystem (magnitudeWidth)

def meshInputs (x : Instance) : List Unit :=
  let slot := magnitudeWidth (2 * mesh x)
  x.agents.flatMap fun _ => slot

def meshOutputs (x : Instance) : List Unit := x.agents.map fun _ => ()

private theorem magnitude_pos (k : Nat) (nonzero : k ≠ 0) : 1 ≤ (magnitudeWidth k).length := by
  rw [magnitudeWidth, ite_eq_right nonzero, List.length_cons]
  omega

theorem meshInputs_length (x : Instance) : (meshInputs x).length =
    (gridBounds x).length * (gridShape x).slotWidth := by
  let width := (magnitudeWidth (2 * mesh x)).length
  have positive : 1 ≤ width := magnitude_pos _ (by simp [mesh])
  have last (count : List Agent) : count.foldl (fun size _ => max size width) width = width := by
    induction count with
    | nil => rfl
    | cons a rest ih => simpa only [List.foldl_cons, max_self] using ih
  have lengths (count : List Agent) : (count.map fun _ => width).sum = count.length * width := by
    induction count with
    | nil => simp
    | cons a rest ih => simp [Nat.succ_mul, Nat.add_comm]
  change (x.agents.flatMap fun _ => magnitudeWidth (2 * mesh x)).length =
    (gridBounds x).length * (gridBounds x).foldl (fun w k => max w (magnitudeWidth k).length) 1
  simp only [List.length_flatMap, gridBounds, List.length_map, List.foldl_map]
  cases x.agents with
  | nil => rfl
  | cons a rest =>
    change ((a :: rest).map fun _ => width).sum =
      (a :: rest).length * ((a :: rest).foldl (fun size _ => max size width) 1)
    rw [lengths, List.foldl_cons, max_eq_right positive, last]

ptime_encoding labelInputEncoding : Instance × Bits

private noncomputable def rawLabelCertificate :
    @Certificate (Instance × Bits) (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) labelBits :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp labelBits_tm_certificate

attribute [local irreducible] rawLabelCertificate

private def meshPorts (x : Instance) : Ports :=
  pairPorts (Instance.binaryEncoding.encode x, meshInputs x, meshOutputs x)

private noncomputable def meshLabel (x : Instance) : BooleanCircuit :=
  specialize rawLabelCertificate (meshPorts x)

def attachMeshLabel (input : Instance × BooleanCircuit) : Tucker.Instance := ⟨gridBounds input.1, input.2⟩

noncomputable def buildMeshTucker (x : Instance) : Tucker.Instance := attachMeshLabel (x, meshLabel x)

theorem meshLabel_correct (x : Instance) (w : Bits) (width : w.length = (meshInputs x).length) :
    (buildMeshTucker x).labeling.valid = true ∧
      (buildMeshTucker x).labeling.inputWidth = (meshInputs x).length ∧
      (buildMeshTucker x).labeling.outputWidth = x.agents.length ∧
      (buildMeshTucker x).labeling.eval w = labelBits (x, w) := by
  have stream : labelInputEncoding.encode (x, w) = (meshPorts x).header ++ encodeList encodeBool w := by
    change constructor 0 (Instance.binaryEncoding.encode x ++ (vertexEncoding.encode w ++ [])) = _
    simp only [constructor, encodeNat_zero, meshPorts, pairPorts, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  have outputs : (labelBits (x, w)).length = (meshPorts x).outputs.length := by
    rw [labelBits_length]
    simp [meshPorts, pairPorts, meshOutputs]
  have correct := specialize_correct rawLabelCertificate (meshPorts x) x w width outputs stream
  exact ⟨correct.1, correct.2.1, correct.2.2.1.trans (by simp [meshPorts, pairPorts, meshOutputs]), correct.2.2.2⟩

theorem buildMeshTucker_valid (x : Instance) (agents : (!x.agents.isEmpty) = true) :
    (buildMeshTucker x).valid .grid = true := by
  let seed := (meshInputs x).map fun _ => false
  obtain ⟨syntaxOK, inputWidth, outputWidth, _⟩ := meshLabel_correct x seed (List.length_map _)
  have nonempty : (!(gridBounds x).isEmpty) = true := by simpa [gridBounds] using agents
  have positive : (gridBounds x).all (fun k => decide (k > 0)) = true := by
    simp [gridBounds, mesh]
  have boundCount : (gridBounds x).length = x.agents.length := List.length_map _
  have width : (buildMeshTucker x).labeling.inputWidth =
      (buildMeshTucker x).bounds.length * (buildMeshTucker x).slotWidth :=
    inputWidth.trans (meshInputs_length x)
  simp only [Tucker.Instance.valid, Tucker.Variant.usesSquare, Bool.not_false, Bool.true_or,
    Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨nonempty, positive⟩, syntaxOK⟩, width⟩, outputWidth.trans boundCount.symm⟩

ptime_compile_compact [meshInputs, meshOutputs, attachMeshLabel]
ptime_encoding meshAttachmentEncoding : Instance × BooleanCircuit

noncomputable def buildMeshTuckerCertificate :
    @Certificate Instance (fun _ => Tucker.Instance) Instance.binaryEncoding
      (fun _ => Tucker.Instance.binaryEncoding) buildMeshTucker := by
  let ports := pairPortsCertificate Instance.binaryEncoding meshInputs meshOutputs meshInputs_tm_certificate
    meshOutputs_tm_certificate
  let circuit := (specializeCertificate rawLabelCertificate).comp ports
  let pair : PairInput Instance.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical meshAttachmentEncoding (by
      intro x c
      change constructor 0 (Instance.binaryEncoding.encode x ++ (BooleanCircuit.binaryEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (pair.adapt attachMeshLabel_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity Instance.binaryEncoding) circuit)

end TFNP.ConsensusHalving
