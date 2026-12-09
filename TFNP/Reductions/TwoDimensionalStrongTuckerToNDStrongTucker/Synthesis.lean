import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.LabelCertificate
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.RecoveryCertificate

/-! # Synthesize the folded-grid labeling circuit -/

namespace TFNP.StrongTuckerFolding

open PTime PTime.Encoding PTime.TM ProgramCircuit

private noncomputable def rawFoldedLabel :
    @Certificate (Tucker.Instance × Bits) (fun _ => Bits) foldedLabelInputEncoding (fun _ => Raw.encoding) labelBits :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp foldedTuckerLabel_tm_certificate

attribute [local irreducible] rawFoldedLabel

private def ports (x : Tucker.Instance) : Ports :=
  pairPorts (Tucker.Instance.binaryEncoding.encode x, foldedInputAxes x, foldedOutputAxes x)

private noncomputable def foldedLabel (x : Tucker.Instance) : BooleanCircuit := specialize rawFoldedLabel (ports x)

noncomputable def buildFolded (x : Tucker.Instance) : NDStrongTucker.Instance := attachLabel (x, foldedLabel x)

private theorem foldedLabel_correct {x : Tucker.Instance} (good : x.valid .strongSquare = true) (p : Bits)
    (size : p.length = (foldedInputAxes x).length) :
    (foldedLabel x).valid = true ∧ (foldedLabel x).inputWidth = (foldedInputAxes x).length ∧
      (foldedLabel x).outputWidth = (gridBounds x).length ∧ (foldedLabel x).eval p = labelBits (x, p) := by
  have stream : foldedLabelInputEncoding.encode (x, p) = (ports x).header ++ encodeList encodeBool p := by
    change constructor 0 (Tucker.Instance.binaryEncoding.encode x ++ (vertexEncoding.encode p ++ [])) = _
    simp only [ports, pairPorts, constructor, encodeNat_zero, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  have count : (labelBits (x, p)).length = (ports x).outputs.length := by
    rw [labelBits_length x p (sourceLayout good).2]
    simp [ports, pairPorts, foldedOutputAxes]
  simpa only [foldedLabel, ports, pairPorts, foldedOutputAxes, List.length_map] using
    specialize_correct rawFoldedLabel (ports x) x p size count stream

private theorem foldedInputAxes_length (x : Tucker.Instance) : (foldedInputAxes x).length = (gridBounds x).length * 3 := by
  simp [foldedInputAxes, List.length_flatMap, List.map_const', List.sum_replicate]

theorem buildFolded_valid {x : Tucker.Instance} (good : x.valid .strongSquare = true) :
    NDStrongTucker.valid (buildFolded x) = true := by
  let circuit := foldedLabel x
  let target := attachLabel (x, circuit)
  have shape := attachLabel_shape x circuit
  obtain ⟨syntaxOK, inputs, outputs, _⟩ := foldedLabel_correct good ((foldedInputAxes x).map (fun _ => false)) (List.length_map _)
  have inputCount : circuit.inputWidth = target.bounds.length * target.slotWidth := by
    rw [NDStrongTucker.slotWidth_eq_three shape, inputs, foldedInputAxes_length]
    rfl
  have positive : target.bounds.all (fun k => decide (k > 0)) = true :=
    List.all_eq_true.mpr (fun k member => by rw [gridBounds_seven x k member]; decide)
  have nonempty : (!target.bounds.isEmpty) = true := by simp [target, attachLabel, gridBounds]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨shape, ?_⟩
  simp only [Tucker.Instance.valid, Tucker.Variant.usesSquare, Bool.not_false, Bool.true_or,
    Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨nonempty, positive⟩, syntaxOK⟩, inputCount⟩, outputs⟩

theorem buildFolded_correct (x : Tucker.Instance) (answer : Tucker.Answer)
    (solution : NDStrongTucker.IsSolution (buildFolded x) answer) :
    Tucker.IsSolution .strongSquare x (recoverFolded (x, answer)) := by
  by_cases good : x.valid .strongSquare = true
  · have width := (foldedLabel_correct good ((foldedInputAxes x).map (fun _ => false)) (List.length_map _)).2.1
    exact recoverFolded_correct (buildFolded_valid good)
      (fun p fits => (foldedLabel_correct good p (fits.trans width)).2.2.2) answer solution
  · cases answer <;> simp [recoverFolded, Tucker.IsSolution, Tucker.checkWith, good]

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding foldedAttachmentEncoding : Tucker.Instance × BooleanCircuit
ptime_compile_compact attachLabel as attachFoldedTucker

noncomputable def buildFoldedCertificate :
    @Certificate Tucker.Instance (fun _ => NDStrongTucker.Instance) Tucker.Instance.binaryEncoding
      (fun _ => Tucker.Instance.binaryEncoding) buildFolded := by
  let framed : PairInput Tucker.Instance.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical foldedAttachmentEncoding (by
      intro x c
      change constructor 0 (Tucker.Instance.binaryEncoding.encode x ++ (BooleanCircuit.binaryEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let circuit := (specializeCertificate rawFoldedLabel).comp
    (pairPortsCertificate Tucker.Instance.binaryEncoding foldedInputAxes foldedOutputAxes foldedTuckerInputs_tm_certificate
      foldedTuckerOutputs_tm_certificate)
  exact (framed.adapt attachFoldedTucker_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity Tucker.Instance.binaryEncoding) circuit)

end TFNP.StrongTuckerFolding
