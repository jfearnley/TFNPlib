import TFNP.Reductions.ContinuousLocalOptToEndOfLine.AnswerStages

/-! # Certified witness selection from an EndOfLine vertex -/

namespace TFNP.ContinuousLocalOpt

open PTime PTime.TM PTime.Encoding LinearFixpoint RationalCircuit Kuhn

private theorem sampleCoordinateValid (p : RationalPoint) (cube : p.inCube = true) :
    ∀ q ∈ p.coordinates, q.valid = true := by
  simp only [RationalPoint.inCube,Bool.and_eq_true,inUnit_iff] at cube
  intro q member
  simp only [RationalPoint.coordinates,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cube.1.1.1
  · exact cube.1.2.1
  · exact cube.2.1

set_option maxHeartbeats 1800000 in
theorem displacementAnswerProgram_eq (x : Instance) (valid : x.valid = true) (wires : Bits) :
    displacementAnswerProgram (x,wires) = cellAnswer x.data (displacementWireKey x.data wires) := by
  let d := x.data
  let key := displacementWireKey d wires
  let pt (k : Nat) := displacementPointFromKey (displacementMesh d,key,k)
  let t (k : Nat) := evaluateUpdateSample d (pt k)
  have dataValid := valid
  simp only [Instance.valid,Bool.and_eq_true] at dataValid
  have model := dataValid.1.1
  simp only [InstanceData.valid,Bool.and_eq_true,beq_iff_eq] at model
  have updateEq (k : Nat) : evaluateWeighted (d.update,(pt k).coordinates) = d.update.evaluate (pt k).coordinates :=
    evaluateWeighted_eq d.update (pt k).coordinates x.updateWeights dataValid.2
      model.1.1.1.1.1.2.symm (sampleCoordinateValid _ (displacementPointFromKey_inCube _ (displacementMesh_pos d) _ k))
  have potentialEq (p : RationalPoint) (cube : p.inCube = true) :
      evaluateWeighted (d.potential,p.coordinates) = d.potential.evaluate p.coordinates :=
    evaluateWeighted_eq d.potential p.coordinates x.potentialWeights dataValid.1.2
      model.1.1.1.1.1.1.1.2.symm (sampleCoordinateValid _ cube)
  have tick (k : Nat) (records : List UpdateSample) :
      sampleTick ⟨d,key,x.valid,k,records⟩ = ⟨d,key,x.valid,k+1,t k :: records⟩ := by
    change SampleState.mk d key x.valid (k+1)
      (⟨pt k,evaluateWeighted (d.update,(pt k).coordinates)⟩ :: records) = _
    rw [updateEq]
    rfl
  have saved : saveSamples (sampleTick (sampleTick (sampleTick (sampleTick (prepareSamples (x,wires)))))) =
      ⟨d,x.valid,t 0,[t 0,t 1,t 2,t 3]⟩ := by
    change saveSamples (sampleTick (sampleTick (sampleTick (sampleTick ⟨d,key,x.valid,0,[]⟩)))) = _
    rw [tick,tick,tick,tick]
    rfl
  rw [displacementAnswerProgram,saved]
  change (if x.valid then makeCellAnswer (d,t 0,[t 0,t 1,t 2,t 3],
    evaluateWeighted (d.potential,(pt 0).coordinates),evaluateWeighted (d.potential,(updateValue d (pt 0)).coordinates))
    else .invalidInstance) = _
  rw [ite_eq_left valid,potentialEq _ (displacementPointFromKey_inCube _ (displacementMesh_pos d) _ 0),
    potentialEq _ (updateCube d (pt 0))]
  rfl

theorem displacementAnswerProgram_invalid (x : Instance) (invalid : x.valid = false) (wires : Bits) :
    displacementAnswerProgram (x,wires) = .invalidInstance := by
  have tick (state : SampleState) : (sampleTick state).usable = state.usable := rfl
  have saved (state : SampleState) : (saveSamples state).usable = state.usable := rfl
  simp only [displacementAnswerProgram,finishDisplacementAnswer,saved,tick,prepareSamples,invalid,
    Bool.false_eq_true,↓reduceIte]

theorem displacementWireKey_correct (d : InstanceData) (wires : Bits) (cell : GridCell 3 (displacementSide d))
    (decoded : decodeGridBits 3 (displacementSide d) (displacementSlotWidth d) wires = some cell) :
    displacementWireKey d wires = cell.key := by
  have representation := bits_of_decodeGridBits decoded
  have fit (v : Nat) (present : v ∈ cell.key.slots 3) : v < 2^displacementSlotWidth d := by
    rcases cell.slot_bound v present with small | small
    · exact small.trans_lt (displacementSlot_dimension_fits d)
    · exact_mod_cast small.trans_le (displacementSlot_side_fits d)
  have slots := decodeSlots_encodeSlots (displacementSlotWidth d) _ fit
  rw [cell.slots_length] at slots
  rw [displacementWireKey,unpackKey_eq,← representation,GridCell.bits]
  change GridKey.fromSlots 3 (decodeSlots (displacementSlotWidth d) (2*3+1)
    (encodeSlots (displacementSlotWidth d) (cell.key.slots 3))) = cell.key
  rw [slots,cell.fromSlots_key]

private noncomputable def sampleTickCertificate :
    @Certificate SampleState (fun _ => SampleState) sampleStateEncoding (fun _ => sampleStateEncoding) sampleTick := by
  let frame : PairInput sampleStateEncoding linearTraceOutputEncoding :=
    PairInput.ofCanonical sampleTraceFrameEncoding (by
      intro state trace
      change constructor 0 (sampleStateEncoding.encode state ++ (linearTraceOutputEncoding.encode trace ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let trace := evaluateWeightedCertificate.comp nextSampleInput_tm_certificate
  exact (frame.adapt addSample_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity sampleStateEncoding) trace)

private noncomputable def finishDisplacementCertificate :
    @Certificate CellWitnessData (fun _ => Answer) cellWitnessDataEncoding
      (fun _ => AnswerData.binaryEncoding)
      (fun state => finishDisplacementAnswer (state,evaluateWeighted (anchorPotentialInput state),
        evaluateWeighted (updatedPotentialInput state))) := by
  let p := evaluateWeightedCertificate.comp anchorPotentialInput_tm_certificate
  let q := evaluateWeightedCertificate.comp updatedPotentialInput_tm_certificate
  let inner : PairInput linearTraceOutputEncoding linearTraceOutputEncoding :=
    PairInput.ofCanonical displacementPotentialPairEncoding (by
      intro p q
      change constructor 0 (linearTraceOutputEncoding.encode p ++ (linearTraceOutputEncoding.encode q ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let values := (inner.adapt (Certificate.identity displacementPotentialPairEncoding)).comp (PairCertificate.pair p q)
  let frame : PairInput cellWitnessDataEncoding displacementPotentialPairEncoding :=
    PairInput.ofCanonical displacementAnswerFrameEncoding (by
      intro saved traces
      change constructor 0 (cellWitnessDataEncoding.encode saved ++
        (displacementPotentialPairEncoding.encode traces ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt finishDisplacementAnswer_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity cellWitnessDataEncoding) values)

noncomputable def displacementAnswerCertificate :
    @Certificate DisplacementAnswerInput (fun _ => Answer) displacementAnswerInputEncoding
      (fun _ => AnswerData.binaryEncoding) displacementAnswerProgram :=
  finishDisplacementCertificate.comp (saveSamples_tm_certificate.comp
    (sampleTickCertificate.comp (sampleTickCertificate.comp
      (sampleTickCertificate.comp (sampleTickCertificate.comp prepareSamples_tm_certificate)))))

end TFNP.ContinuousLocalOpt
