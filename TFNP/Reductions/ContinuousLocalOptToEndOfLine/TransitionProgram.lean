import TFNP.Reductions.ContinuousLocalOptToEndOfLine.ColorBatch
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.GridWalk
import TFNP.Reductions.LinearFixpointToEndOfLine.GridTransitionBatch

/-! # Implement the oriented grid step at the selected binary width -/

namespace TFNP.ContinuousLocalOpt

open LinearFixpoint Kuhn PTime PTime.Encoding PTime.TM

abbrev DisplacementStepInput := InstanceData × Bool × Bits
abbrev DisplacementStepPrepared := GridTransitionData × WeightedCellInput

def displacementAxes : List Unit := [(),(),()]

def prepareDisplacementStep (input : DisplacementStepInput) : DisplacementStepPrepared :=
  let (d,outgoing,wires) := input
  let mesh := displacementMesh d
  let side := 3*mesh
  let width := displacementGridTicks d
  let key := unpackKey (displacementAxes,width,wires)
  let accepted := packKey (displacementAxes,width,key) == wires && GridKey.check (key,3,side)
  (⟨key,width,displacementAxes,side,outgoing,wires,accepted⟩,(d.update,mesh,key))

def displacementStepProgram (input : DisplacementStepInput) : Bits :=
  let (state,cell) := prepareDisplacementStep input
  finishGridTransition (state,weightedColorBatch cell)

set_option maxHeartbeats 1200000 in
theorem displacementStepProgram_eq (x : Instance) (valid : x.valid = true) (outgoing : Bool) (wires : Bits) :
    displacementStepProgram (x.data,outgoing,wires) = displacementStep x.data wires outgoing := by
  let d := x.data
  let width := displacementGridTicks d
  let side := 3*displacementMesh d
  let family := displacementFamily d
  let key := unpackKey (displacementAxes,width,wires)
  have sideEq : (side : Int) = displacementSide d := by unfold side displacementSide; push_cast; rfl
  have keyEq : key = GridKey.fromSlots 3 (decodeSlots (displacementSlotWidth d) 7 wires) :=
    unpackKey_eq displacementAxes width wires
  have decodeEq : decodeGridBits 3 (displacementSide d) (displacementSlotWidth d) wires =
      ((key.decode 3 (displacementSide d)).filter fun cell => cell.bits (displacementSlotWidth d) == wires) := by
    unfold decodeGridBits
    dsimp only
    rw [← keyEq]
    cases key.decode 3 (displacementSide d) <;> simp only [Option.filter_none,Option.filter_some]
  have equivalent : GridKey.check (key,3,side) = true ↔ (key.decode 3 (displacementSide d)).isSome = true := by
    rw [← sideEq]
    exact GridKey.check_spec ..
  change (if packKey (displacementAxes,width,key) == wires && GridKey.check (key,3,side) then
    packKey (displacementAxes,width,GridKey.stepFromLabels
      (key,3,side,outgoing,weightedColorBatch (d.update,displacementMesh d,key))) else wires) =
    stepGridBits family (displacementSide_pos d) (displacementSlotWidth d) wires outgoing
  rw [stepGridBits,decodeEq]
  cases decoded : key.decode 3 (displacementSide d) with
  | none =>
    have rejected : GridKey.check (key,3,side) = false := by
      apply Bool.eq_false_iff.mpr
      intro checked
      have contradicted := equivalent.mp checked
      simp [decoded] at contradicted
    simp [rejected]
  | some cell =>
    have checked : GridKey.check (key,3,side) = true := equivalent.mpr (by simp [decoded])
    have keySeen := key.key_of_decode cell decoded
    have packed : packKey (displacementAxes,width,key) = cell.bits (displacementSlotWidth d) := by
      rw [packKey_eq, ← keySeen]
      rfl
    rw [packed]
    simp only [checked,Bool.and_true,Option.filter_some]
    split
    · have short : key.origin.length ≤ 3 := by
        rw [← keySeen]
        simpa only [GridCell.key,List.length_ofFn] using cell.bound
      have next {domain : Int} (f : ColorFamily 3 domain) (positive : 0 < domain)
          (c : GridCell 3 domain) (eq : (side : Int) = domain) : GridKey.stepFromLabels
          (c.key,3,side,outgoing,List.ofFn fun i => (c.simplex.labels (f.color c.dimension c.bound) i).val) =
          (c.step f positive outgoing).key := by
        subst domain
        exact c.stepFromLabels_eq f positive outgoing
      rw [weightedColorBatch_eq _ short,← keySeen,weightedCellLabels_correct x valid cell,next family (displacementSide_pos d) cell sideEq,packKey_eq]
      rfl
    · rfl

private def preparedStepState (input : DisplacementStepPrepared) : GridTransitionData := input.1
private def preparedStepCell (input : DisplacementStepPrepared) : WeightedCellInput := input.2

ptime_encoding displacementStepInputEncoding : DisplacementStepInput
ptime_encoding displacementStepPreparedEncoding : DisplacementStepPrepared
ptime_encoding displacementStepFinishEncoding : GridTransitionData × List Nat

ptime_compile prepareDisplacementStep
ptime_compile preparedStepState
ptime_compile preparedStepCell

noncomputable def displacementStepCertificate :
    @Certificate DisplacementStepInput (fun _ => Bits) displacementStepInputEncoding
      (fun _ => gridTransitionOutputEncoding) displacementStepProgram := by
  let labels := weightedColorBatchCertificate.comp preparedStepCell_tm_certificate
  let frame : PairInput gridTransitionDataEncoding weightedColorsEncoding :=
    PairInput.ofCanonical displacementStepFinishEncoding (by
      intro state labels
      change constructor 0 (gridTransitionDataEncoding.encode state ++
        (weightedColorsEncoding.encode labels ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact ((frame.adapt finishGridTransition_tm_certificate).comp
    (PairCertificate.pair preparedStepState_tm_certificate labels)).comp prepareDisplacementStep_tm_certificate

end TFNP.ContinuousLocalOpt
