import TFNP.Data.Circuit.RationalTrace.WeightedEvaluation
import TFNP.Reductions.ContinuousLocalOptToLocalOpt.RoundedRecovery
import TFNP.Problems.LocalOpt

/-! # Fixed-width next and cost programs for the rounded CLS instance -/

namespace TFNP.ContinuousLocalOpt

open RationalCircuit Kuhn PTime PTime.Encoding PTime.TM

abbrev LocalProgramInput := InstanceData × Bool × Bits

structure RoundedProgramData where
  data : InstanceData
  cost : Bool
  point : RationalPoint
  deriving BinaryEncoding

def prepareRoundedProgram (input : LocalProgramInput) : RoundedProgramData :=
  let (data,cost,bits) := input
  ⟨data,cost,pointOnDiscreteMesh (data,bits)⟩

def roundedTraceInput (saved : RoundedProgramData) : WeightedEvaluationInput :=
  (if saved.cost then saved.data.potential else saved.data.update,saved.point.coordinates)

def finishRoundedProgram (input : RoundedProgramData × List Rational) : Bits :=
  let (saved,traceValues) := input
  let d := saved.data
  if saved.cost then
    (writeSlot (discreteVertexAxes d,(integerCost (d.epsilon,d.potentialAt traceValues)).toNat)).reverse
  else roundPointBits (d,d.updateAt traceValues)

def localProgram (arg : LocalProgramInput) : Bits :=
  let saved := prepareRoundedProgram arg
  finishRoundedProgram (saved,evaluateWeighted (roundedTraceInput saved))

theorem RationalPoint.coord_valid (p : RationalPoint) (cube : p.inCube = true) :
    ∀ q ∈ p.coordinates, q.valid = true := by
  simp only [RationalPoint.inCube,Bool.and_eq_true,inUnit_iff] at cube
  intro q member
  simp only [RationalPoint.coordinates,List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cube.1.1.1
  · exact cube.1.2.1
  · exact cube.2.1

theorem localProgram_next (x : Instance) (valid : x.valid = true) (bits : Bits) :
    localProgram (x.data,false,bits) = roundedUpdate (x.data,bits) := by
  have dataValid := valid
  simp only [Instance.valid,Bool.and_eq_true] at dataValid
  have model := dataValid.1.1
  simp only [InstanceData.valid,Bool.and_eq_true,beq_iff_eq] at model
  let point := pointOnDiscreteMesh (x.data,bits)
  have width : point.coordinates.length = x.data.update.inputs.length := model.1.1.1.1.1.2.symm
  have traceEq := evaluateWeighted_eq x.data.update point.coordinates x.updateWeights dataValid.2 width
    (point.coord_valid (pointOnDiscreteMesh_inCube _ _))
  change finishRoundedProgram (prepareRoundedProgram (x.data,false,bits),
    evaluateWeighted (x.data.update,point.coordinates)) = _
  rw [traceEq]
  rfl

theorem localProgram_cost (x : Instance) (valid : x.valid = true) (bits : Bits) :
    localProgram (x.data,true,bits) = (writeSlot (discreteVertexAxes x.data,roundedCost (x.data,bits))).reverse := by
  have dataValid := valid
  simp only [Instance.valid,Bool.and_eq_true] at dataValid
  have model := dataValid.1.1
  simp only [InstanceData.valid,Bool.and_eq_true,beq_iff_eq] at model
  let point := pointOnDiscreteMesh (x.data,bits)
  have width : point.coordinates.length = x.data.potential.inputs.length := model.1.1.1.1.1.1.1.2.symm
  have traceEq := evaluateWeighted_eq x.data.potential point.coordinates x.potentialWeights dataValid.1.2 width
    (point.coord_valid (pointOnDiscreteMesh_inCube _ _))
  change finishRoundedProgram (prepareRoundedProgram (x.data,true,bits),
    evaluateWeighted (x.data.potential,point.coordinates)) = _
  rw [traceEq]
  rfl

theorem localProgram_length (input : LocalProgramInput) :
    (localProgram input).length = (discreteVertexAxes input.1).length := by
  rcases input with ⟨d,cost,bits⟩
  cases cost
  · simp only [localProgram,finishRoundedProgram,prepareRoundedProgram,Bool.false_eq_true,↓reduceIte,
      roundPointBits,writeSlots_eq,encodeSlots_length,roundPointIndices,discreteVertexAxes,
      List.length_append,List.length_cons,List.length_nil]
    omega
  · simp [localProgram,finishRoundedProgram,prepareRoundedProgram,writeSlot_eq]

private theorem reverse_decode (bits : Bits) : bits.reverse.foldl LocalOpt.unsignedStep 0 = decodeSlot bits := by
  induction bits with
  | nil => rfl
  | cons b tail ih =>
    simp only [List.reverse_cons,List.foldl_append,ih,decodeSlot,List.foldl_cons,List.foldl_nil,
      LocalOpt.unsignedStep,add_comm]

theorem localProgram_cost_value (x : Instance) (valid : x.valid = true) (bits : Bits) :
    (localProgram (x.data,true,bits)).foldl LocalOpt.unsignedStep 0 = roundedCost (x.data,bits) := by
  have model := valid
  simp only [Instance.valid,Bool.and_eq_true,InstanceData.valid,decide_eq_true_eq] at model
  have bound := roundedCost_bound x.data bits model.1.1.1.1.1.2 model.1.1.1.1.2
  rw [localProgram_cost x valid,writeSlot_eq,reverse_decode]
  apply decodeSlot_encodeSlot
  refine bound.trans_lt ((discreteCost_fits _).trans_le (Nat.pow_le_pow_right (by decide) ?_))
  simp only [discreteVertexAxes,List.length_append]
  omega

ptime_encoding localProgramInputEncoding : LocalProgramInput
ptime_encoding roundedProgramDataEncoding : RoundedProgramData
ptime_encoding roundedProgramResultEncoding : RoundedProgramData × List Rational

ptime_compile prepareRoundedProgram
ptime_compile roundedTraceInput
ptime_compile finishRoundedProgram

noncomputable def localProgramCertificate :
    @Certificate LocalProgramInput (fun _ => Bits) localProgramInputEncoding
      (fun _ => vertexEncoding) localProgram := by
  let frame : PairInput roundedProgramDataEncoding LinearFixpoint.linearTraceOutputEncoding :=
    PairInput.ofCanonical roundedProgramResultEncoding (by
      intro x ys
      change constructor 0 (roundedProgramDataEncoding.encode x ++
        (LinearFixpoint.linearTraceOutputEncoding.encode ys ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let values := evaluateWeightedCertificate.comp roundedTraceInput_tm_certificate
  let saved := Certificate.identity roundedProgramDataEncoding
  let finish := frame.adapt finishRoundedProgram_tm_certificate
  exact (finish.comp (PairCertificate.pair saved values)).comp prepareRoundedProgram_tm_certificate

end TFNP.ContinuousLocalOpt
