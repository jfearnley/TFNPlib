import TFNP.Problems.ContinuousLocalOpt.BoundedTotality
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.CellPoints

/-! # Select and check the answer at a fully colored grid cell -/

namespace TFNP.ContinuousLocalOpt

open Kuhn PTime.Encoding

def cellPoints (d : InstanceData) (key : GridKey) : List RationalPoint :=
  (List.range 4).map fun k => displacementPointFromKey (displacementMesh d,key,k)

structure UpdateSample where
  point : RationalPoint
  traceValues : List Rational
  deriving BinaryEncoding

def evaluateUpdateSample (d : InstanceData) (p : RationalPoint) : UpdateSample :=
  ⟨p,d.update.evaluate p.coordinates⟩

def rejectsUpdateSample (d : InstanceData) (anchor test : UpdateSample) : Bool :=
  exceedsUpdateLipschitz d.lipschitz anchor.point test.point
    (d.updateAt anchor.traceValues) (d.updateAt test.traceValues)

def makeCellAnswer (input : InstanceData × UpdateSample × List UpdateSample × List Rational × List Rational) : Answer :=
  let (d,anchor,samples,potential,afterUpdate) := input
  match samples.find? (rejectsUpdateSample d anchor) with
  | some other => .updateViolation anchor.point other.point anchor.traceValues other.traceValues
  | none =>
    if ((d.potentialAt potential).subRaw d.epsilon).le (d.potentialAt afterUpdate) then
      .optimum anchor.point potential anchor.traceValues afterUpdate
    else .potentialViolation anchor.point (d.updateAt anchor.traceValues) potential afterUpdate

def cellAnswer (d : InstanceData) (key : GridKey) : Answer :=
  let point := displacementPointFromKey (displacementMesh d,key,0)
  let anchor := evaluateUpdateSample d point
  let tests := (cellPoints d key).map (evaluateUpdateSample d)
  makeCellAnswer (d,anchor,tests,d.potential.evaluate point.coordinates,
    d.potential.evaluate (updateValue d point).coordinates)

private theorem boolOptimum (d : InstanceData) (valid : d.valid = true) (p : RationalPoint) :
    ((potentialValue d p).subRaw d.epsilon).le (potentialValue d (updateValue d p)) = true ↔
      (potentialValue d p).toRat-d.epsilon.toRat ≤ (potentialValue d (updateValue d p)).toRat := by
  have facts := valid
  simp only [InstanceData.valid,Bool.and_eq_true] at facts
  have epsDen := ((Rational.valid_iff _).mp facts.1.1.1.2).1
  have den (u : RationalPoint) : 0 < (potentialValue d u).denominator := by
    have value := potentialValue_inUnit d u
    exact ((Rational.valid_iff _).mp ((inUnit_iff _).mp value).1).1
  rw [Rational.le_iff_of_pos (Rational.subRaw_pos (den p) epsDen) (den _),Rational.subRaw_toRat (den p) epsDen]

private theorem acceptAnswer (x : Instance) (valid : x.valid = true) (a : Answer)
    (size : a.encodedLength ≤ x.cutoff) (checked : check (x.data,a) = true) : IsSolution x a := by
  have dataValid : x.data.valid = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  cases a
  · simp [check,dataValid] at checked
  all_goals simp [IsSolution,checkBounded,valid,size,checked]

set_option maxHeartbeats 1700000 in
theorem cellAnswer_correct (x : Instance) (valid : x.valid = true) (cell : GridCell 3 (displacementSide x.data))
    (full : cell.dimension = 3)
    (colors : (cell.simplex.labels ((displacementFamily x.data).color cell.dimension cell.bound)).Panchromatic) :
    IsSolution x (cellAnswer x.data cell.key) := by
  let d := x.data
  let mesh := displacementMesh d
  let pt (k : Nat) := displacementPointFromKey (mesh,cell.key,k)
  let p := pt 0
  let q := updateValue d p
  let anchor := evaluateUpdateSample d p
  let tests := (cellPoints d cell.key).map (evaluateUpdateSample d)
  let test := rejectsUpdateSample d anchor
  have facts := valid
  simp only [Instance.valid,Bool.and_eq_true] at facts
  have sourceValid := facts.1.1
  have model := sourceValid
  simp only [InstanceData.valid,Bool.and_eq_true] at model
  have lipPos := ((Rational.valid_iff _).mp model.1.2).1
  have cube (k : Nat) : (pt k).inCube = true := displacementPointFromKey_inCube _ (displacementMesh_pos d) _ _
  have size (k : Nat) : ∀ r ∈ (pt k).coordinates, r.encodedLength ≤ 32*x.sizeMeasure :=
    displacementPointFromKey_size x cell.key k
  have test_iff (k : Nat) : test (evaluateUpdateSample d (pt k)) = true ↔
      d.lipschitz.toRat^2*squaredDistance p.toPoint (pt k).toPoint <
        squaredDistance q.toPoint (updateValue d (pt k)).toPoint :=
    exceedsUpdateLipschitz_iff d.lipschitz p (pt k) q (updateValue d (pt k)) lipPos (cube 0) (cube k)
      (updateCube d p) (updateCube d (pt k))
  have budget := roundedAnswers_size x valid
  unfold cellAnswer makeCellAnswer
  change IsSolution x (match tests.find? test with
    | some other => .updateViolation p other.point anchor.traceValues other.traceValues
    | none => if ((potentialValue d p).subRaw d.epsilon).le (potentialValue d q) then optimumOn d p
      else potentialViolationOn d p q)
  cases found : tests.find? test with
  | some other =>
    have seen := List.mem_of_find?_eq_some found
    obtain ⟨v,vMem,rfl⟩ := List.mem_map.mp seen
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp vMem
    have bad := (test_iff k).mp (List.find?_some found)
    exact acceptAnswer x valid (updateViolationOn d p (pt k)) (budget.2.2 _ _ (cube 0) (cube k) (size 0) (size k))
      (updateViolationOn_checked d sourceValid p (pt k) (cube 0) (cube k) bad)
  | none =>
    let s : Simplex 3 := full ▸ cell.simplex
    have chamber : s.InChamber (displacementSide d) := by
      rcases cell with ⟨n,h,s,domain⟩
      change n = 3 at full
      subst n
      exact domain
    have allColors : Function.Surjective (LinearFixpoint.kuhnColor d.update mesh s) := by
      rcases cell with ⟨n,h,s,domain⟩
      change n = 3 at full
      subst n
      change (s.labels ((displacementFamily d).color 3 h)).Panchromatic at colors
      rw [show (displacementFamily d).color 3 h = _ from displacementFamily_top d] at colors
      exact colors
    have relate (j : Fin 4) : pt j.val = sampledCellPoint mesh s j :=
      displacementPointFromKey_correct mesh cell full j
    have noBreak (j : Fin 4) : squaredDistance q.toPoint (updateValue d (pt j.val)).toPoint ≤
        d.lipschitz.toRat^2 * squaredDistance p.toPoint (pt j.val).toPoint := by
      apply le_of_not_gt
      intro bad
      exact List.find?_eq_none.mp found _
        (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.mpr j.isLt))) ((test_iff j.val).mpr bad)
    have enough : (potentialValue d p).toRat - d.epsilon.toRat ≤ (potentialValue d q).toRat ∨
        d.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint <
          ((potentialValue d p).toRat - (potentialValue d q).toRat)^2 := by
      have fromCell := sampledCell_witness d sourceValid s chamber allColors (0 : Fin 4) (fun j => by
        rw [← relate 0,← relate j]
        exact noBreak j)
      have see : sampledCellPoint (displacementMesh d) s (0 : Fin 4) = p := (relate (0 : Fin 4)).symm
      dsimp only at fromCell
      rwa [see] at fromCell
    change IsSolution x (if ((potentialValue d p).subRaw d.epsilon).le (potentialValue d q) = true
      then optimumOn d p else potentialViolationOn d p q)
    split
    · rename_i guard
      exact acceptAnswer x valid _ (budget.1 _ (cube 0) (size 0))
        (optimumOn_checked d sourceValid p (cube 0) ((boolOptimum d sourceValid p).mp guard))
    · rename_i guard
      exact acceptAnswer x valid _ (budget.2.1 _ _ (cube 0) (cube 0) (size 0) (size 0))
        (potentialViolationOn_checked d sourceValid p q (cube 0) (updateCube d p)
          (enough.resolve_left (fun h => guard ((boolOptimum d sourceValid p).mpr h))))

end TFNP.ContinuousLocalOpt
