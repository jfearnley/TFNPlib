import TFNP.Reductions.BrouwerToKuhnSperner.RecoveryProgram
import TFNP.Reductions.BrouwerToKuhnSperner.Residual
import TFNP.Problems.Brouwer.WitnessSize

/-! # Every fully colored simplex supplies a checked Brouwer witness -/

namespace TFNP.Brouwer

open Kuhn RationalCircuit LinearFixpoint ContinuousLocalOpt

private def exactSample (x : Instance) (p : List Rational) : Sample := ⟨p,x.circuit.evaluate p⟩

private theorem instanceFacts (x : Instance) (valid : x.valid = true) :
    x.circuit.checkWeights x.weights = true ∧ x.circuit.inputs.length = x.circuit.outputs.length ∧
      0 < x.mesh ∧ 0 < x.epsilon.denominator ∧
      ((x.lipschitz : Rat)+2)/(x.mesh : Rat) ≤ x.epsilon.toRat := by
  simp only [Instance.valid,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨checked,square⟩,mesh⟩,den⟩,_⟩,fits⟩ := valid
  refine ⟨checked,square,mesh,den,?_⟩
  have inequality := (Rational.le_iff_of_pos mesh den).mp fits
  rw [Rational.toRat_eq_div] at inequality
  change (((x.lipschitz+2 : Nat) : Int) : Rat) / (x.mesh : Rat) ≤ _ at inequality
  simpa using inequality

private theorem vertexPoint_width (x : Instance) (key : GridKey) (k : Nat)
    (width : key.origin.length = x.circuit.inputs.length) :
    (vertexPoint x.mesh key k).length = x.circuit.inputs.length := by
  simp only [vertexPoint,clippedGridSample,samplePoint_length,List.length_map,keyVertexWeights_length,width]

private theorem exactSample_checked (x : Instance) (valid : x.valid = true) (key : GridKey) (k : Nat)
    (width : key.origin.length = x.circuit.inputs.length) :
    (exactSample x (vertexPoint x.mesh key k)).check x = true := by
  obtain ⟨checked,_,mesh,_,_⟩ := instanceFacts x valid
  have cValid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  let point := vertexPoint x.mesh key k
  have pointWidth := vertexPoint_width x key k width
  have unit : point.all inUnit = true := clippedGridSample_unit _ mesh _
  have canonical : point.all Rational.valid = true :=
    List.all_eq_true.mpr (fun q member => ((inUnit_iff q).mp (List.all_eq_true.mp unit q member)).1)
  have each (q : Rational) (member : q ∈ point) : (inUnit q && x.mesh % q.denominator == 0) = true := by
    exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp unit q member,
      beq_iff_eq.mpr (Nat.dvd_iff_mod_eq_zero.mp (clippedGridSample_dvd _ _ q member))⟩
  change (point.length == x.circuit.inputs.length && _ && checkTrace x.circuit point (x.circuit.evaluate point)) = true
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr pointWidth,List.all_eq_true.mpr each⟩,
    checkTrace_evaluate x.circuit point cValid pointWidth.symm canonical⟩

private theorem batchBlock {α β : Type} (xs : List α) (f : α → List β) (size : Nat)
    (fixed : ∀ a ∈ xs, (f a).length = size) (i : Nat) (hi : i < xs.length) :
    (((xs.flatMap f).drop (i*size)).take size) = f xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    have length := fixed a List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul,List.drop_zero,List.flatMap_cons,List.getElem_cons_zero]
      exact List.take_left' length
    | succ i =>
      simp only [Nat.succ_mul,List.flatMap_cons,List.getElem_cons_succ]
      rw [Nat.add_comm, ← List.drop_drop, List.drop_left' length]
      exact ih (fun p h => fixed p (List.mem_cons_of_mem _ h)) i (Nat.lt_of_succ_lt_succ hi)

private theorem sampleRows_exact (x : Instance) (valid : x.valid = true) (key : GridKey)
    (width : key.origin.length = x.circuit.inputs.length) :
    let data : RecoveryData := ⟨x,cellPoints x.mesh key⟩
    sampleRows (data,evaluateWeightedBatch (evaluationInput data)) = data.points.map (exactSample x) := by
  let points := cellPoints x.mesh key
  let data : RecoveryData := ⟨x,points⟩
  obtain ⟨checked,_,mesh,_,_⟩ := instanceFacts x valid
  have member (p : List Rational) (h : p ∈ points) : ∃ k, p = vertexPoint x.mesh key k := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    exact ⟨k,rfl⟩
  have widths (p : List Rational) (h : p ∈ points) : p.length = x.circuit.inputs.length := by
    obtain ⟨k,rfl⟩ := member p h
    exact vertexPoint_width x key k width
  have canonical (p : List Rational) (h : p ∈ points) (q : Rational) (inPoint : q ∈ p) : q.valid = true := by
    obtain ⟨k,rfl⟩ := member p h
    have unit := List.all_eq_true.mp (clippedGridSample_unit x.mesh mesh (keyVertexWeights (key.origin,key.order,k))) q inPoint
    exact ((inUnit_iff q).mp unit).1
  change sampleRows (data,evaluateWeightedBatch (x.circuit,points)) = points.map (exactSample x)
  rw [evaluateWeightedBatch_eq x.circuit x.weights points checked widths canonical]
  apply List.ext_getElem
  · simp only [sampleRows,List.length_map,List.length_zipIdx,data]
  · intro i h1 h2
    have inside : i < points.length := by simpa only [List.length_map] using h2
    simp only [sampleRows,data,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,exactSample]
    rw [batchBlock points x.circuit.evaluate x.circuit.gates.length (fun _ _ => evaluateGates_length ..) i inside]

private theorem sampleAt_key (x : Instance) (cell : GridCell x.circuit.inputs.length x.gridSide)
    (i : Fin (cell.dimension+1)) : vertexPoint x.mesh cell.key i.val = kuhnPoint x.mesh cell.simplex i := by
  rw [vertexPoint, cell.keyVertexWeights_correct]
  simp only [clippedGridSample, kuhnPoint, kuhnCoordinates, gridCoordinates, List.map_ofFn]
  rfl

set_option maxHeartbeats 1000000 in
private theorem selectAnswer_correct (x : Instance) (valid : x.valid = true) (anchor : Sample) (samples : List Sample)
    (anchorOK : anchor.check x = true) (checked : ∀ s ∈ samples, s.check x = true)
    (small : (∀ s ∈ samples, ∀ i < x.circuit.outputs.length, violatesLipschitz x anchor s i = false) →
      approximate x anchor = true) : IsSolution x (selectAnswer x anchor samples) := by
  unfold selectAnswer
  let candidates := violationCandidates x samples
  let rejects := fun (sample,i) => violatesLipschitz x anchor sample i
  change IsSolution x (match candidates.find? rejects with
    | none => .approximate anchor
    | some (other,i) => .lipschitzViolation anchor other i)
  cases found : candidates.find? rejects with
  | none =>
    have good (s : Sample) (member : s ∈ samples) (i : Nat) (inside : i < x.circuit.outputs.length) :
        violatesLipschitz x anchor s i = false := by
      have no : ∀ pair ∈ candidates, ¬ rejects pair := List.find?_eq_none.mp found
      have present : (s,i) ∈ candidates := List.mem_flatMap.mpr
        ⟨s,member,List.mem_map_of_mem (List.mem_range.mpr inside)⟩
      exact Bool.eq_false_of_not_eq_true (no (s,i) present)
    have size := approximate_fits x valid anchor anchorOK
    change (x.valid && decide ((Answer.approximate anchor).encodedLength ≤ x.cutoff) &&
      anchor.check x && approximate x anchor) = true
    rw [valid, decide_eq_true size, anchorOK, small good]
    rfl
  | some hit =>
    have present := List.mem_of_find?_eq_some found
    have exceeds : rejects hit = true := List.find?_some found
    obtain ⟨s,member,foundIn⟩ := List.mem_flatMap.mp present
    obtain ⟨i,range,rfl⟩ := List.mem_map.mp foundIn
    have checkedOther := checked _ member
    have axisBound : i < x.circuit.outputs.length := List.mem_range.mp range
    have square := (instanceFacts x valid).2.1
    have size := violation_fits x valid anchor s i anchorOK checkedOther (square.symm ▸ axisBound)
    change (x.valid && decide ((Answer.lipschitzViolation anchor s i).encodedLength ≤ x.cutoff) &&
      anchor.check x && s.check x && violatesLipschitz x anchor s i) = true
    rw [valid,decide_eq_true size,anchorOK,checkedOther,show violatesLipschitz x anchor s i = true from exceeds]
    rfl

theorem recover_of_full (x : Instance) (valid : x.valid = true) (cell : GridCell x.circuit.inputs.length x.gridSide)
    (top : cell.dimension = x.circuit.inputs.length) (full : Function.Surjective (kuhnColor x.circuit x.mesh cell.simplex)) :
    IsSolution x (recover (x,.panchromatic cell.key)) := by
  let points := cellPoints x.mesh cell.key
  let data : RecoveryData := ⟨x,points⟩
  let samples := points.map (exactSample x)
  let anchor := exactSample x (vertexPoint x.mesh cell.key 0)
  have width : cell.key.origin.length = x.circuit.inputs.length := (List.length_ofFn ..).trans top
  have anchorHead : samples.headD ⟨[],[]⟩ = anchor := by
    simp [samples,points,cellPoints,List.range_succ_eq_map,anchor]
  change IsSolution x (finishRecovery (data,evaluateWeightedBatch (evaluationInput data)))
  unfold finishRecovery
  simp only [data,valid,↓reduceIte]
  rw [show sampleRows (data,evaluateWeightedBatch (evaluationInput data)) = samples from sampleRows_exact x valid _ width,
    anchorHead]
  apply selectAnswer_correct x valid anchor samples (exactSample_checked x valid _ _ width)
  · intro s member
    obtain ⟨p,listed,rfl⟩ := List.mem_map.mp member
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp listed
    exact exactSample_checked x valid _ _ width
  · intro no
    obtain ⟨_,square,mesh,epsPos,fits⟩ := instanceFacts x valid
    have anchorOK := exactSample_checked x valid cell.key 0 width
    have residual := (approximate_iff x anchor anchorOK epsPos).mpr
    apply residual
    intro i inside
    have iFits : i < cell.dimension := by rwa [top]
    let j : Fin cell.dimension := ⟨i,iFits⟩
    have localBound (k : Fin (cell.dimension+1)) (axis : Fin cell.dimension) :
        |kuhnImage x.circuit x.mesh cell.simplex 0 axis - kuhnImage x.circuit x.mesh cell.simplex k axis| ≤
          (x.lipschitz : Rat)/(x.mesh : Rat) := by
      let witness := exactSample x (vertexPoint x.mesh cell.key k.val)
      have length : cell.key.origin.length = cell.dimension := List.length_ofFn ..
      have inside : k.val < cell.key.origin.length+1 := by rw [length]; exact k.isLt
      have member : witness ∈ samples := List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.mpr inside))
      have witnessOK := exactSample_checked x valid cell.key k.val width
      have axisBound : axis.val < x.circuit.outputs.length := axis.isLt.trans_eq (top.trans square)
      by_contra exceeds
      have violation : violatesLipschitz x anchor witness axis.val = true := by
        apply (violatesLipschitz_iff x anchor witness axis.val anchorOK witnessOK).mpr
        refine ⟨axisBound,?_⟩
        intro l hl
        let coord : Fin cell.dimension := ⟨l,by rwa [top]⟩
        have near := one_mesh_distance cell.domain x.mesh mesh 0 k coord
        have bounded := mul_le_mul_of_nonneg_left near (show (0 : Rat) ≤ x.lipschitz by positivity)
        change _ * |(read (vertexPoint x.mesh cell.key 0) l).toRat -
          (read (vertexPoint x.mesh cell.key k.val) l).toRat| <
          |(onOutput x.circuit (x.circuit.evaluate (vertexPoint x.mesh cell.key 0)) axis.val).toRat -
            (onOutput x.circuit (x.circuit.evaluate (vertexPoint x.mesh cell.key k.val)) axis.val).toRat|
        rw [show vertexPoint x.mesh cell.key 0 = kuhnPoint x.mesh cell.simplex 0 from sampleAt_key x cell 0,
          sampleAt_key x cell k]
        change _ < |kuhnImage x.circuit x.mesh cell.simplex 0 axis - kuhnImage x.circuit x.mesh cell.simplex k axis|
        exact (by simpa only [mul_one_div] using bounded : _ ≤ (x.lipschitz : Rat)/x.mesh).trans_lt (lt_of_not_ge exceeds)
      exact Bool.false_ne_true ((no witness member axis.val axisBound).symm.trans violation)
    have bound := kuhnResidual_of_localBounds cell.domain x mesh full localBound j
    change |(onOutput x.circuit (x.circuit.evaluate (vertexPoint x.mesh cell.key 0)) i).toRat -
      (read (vertexPoint x.mesh cell.key 0) i).toRat| ≤ _
    rw [show vertexPoint x.mesh cell.key 0 = kuhnPoint x.mesh cell.simplex 0 from sampleAt_key x cell 0]
    exact bound.trans fits

theorem recover_zero_dimensional (x : Instance) (valid : x.valid = true) (zero : x.circuit.inputs.length = 0) :
    IsSolution x (recover (x,.invalidInstance)) := by
  let key : GridKey := ⟨[],[]⟩
  let anchor := exactSample x (vertexPoint x.mesh key 0)
  have width : key.origin.length = x.circuit.inputs.length := zero.symm
  have onlyAnchor : (cellPoints x.mesh key).map (exactSample x) = [anchor] := by
    simp [cellPoints,key,anchor,List.range_succ_eq_map]
  change IsSolution x (finishRecovery (⟨x,cellPoints x.mesh key⟩,
    evaluateWeightedBatch (evaluationInput ⟨x,cellPoints x.mesh key⟩)))
  simp only [finishRecovery,valid,↓reduceIte,sampleRows_exact x valid key width,onlyAnchor,List.headD_cons]
  have checked := exactSample_checked x valid key 0 width
  apply selectAnswer_correct x valid anchor [anchor] checked
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact checked
  · intro _
    simp [approximate,zero]

end TFNP.Brouwer
