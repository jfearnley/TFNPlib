import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldProgram
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldedSquare

/-! # The coordinate and sign semantics of the folded-square program -/

namespace TFNP.StrongTuckerFolding

open PlanarPath

def squarePoint (x : Tucker.Instance) (coords : List Nat) : FoldedSquare :=
  let plan := squarePlan x
  let cap := symmetricPad plan.foldedLast (finalAxisMargin plan.foldedLast)
  let added := coords.drop 2
  (cap (coords[0]?.getD 0), added.take plan.steps.length,
    cap (coords[1]?.getD 0), added.drop plan.steps.length)

def sourceBits (x : Tucker.Instance) (xy : Nat × Nat) : Bits :=
  let restore := evenWidthDecode (squarePlan x).sourceLast
  GridCoordinates.encode (GridCoordinates.slotTicks x.bounds) [restore xy.1, restore xy.2]

def sourceLabels (x : Tucker.Instance) (xy : Nat × Nat) : Bits := x.labeling.eval (sourceBits x xy)

def baseIndex (axis : Bool) : Nat := if axis then 1 else 0

def sourceSign (x : Tucker.Instance) (xy : Nat × Nat) (axis : Bool) : Bool :=
  (sourceLabels x xy)[baseIndex axis]?.getD false

theorem decodePoint_eq (x : Tucker.Instance) (p : Bits) :
    decodePoint x p = sourceBits x (decodeSquare (squarePlan x).steps (squarePoint x (decodeSlots (gridBounds x) p))) := by
  rw [decodePoint_eq_traces]
  let steps := (squarePlan x).steps
  let point := squarePoint x (decodeSlots (gridBounds x) p)
  let u := decodeSymmetricAxis steps point
  let v := decodeSymmetricAxis steps (swapFoldedSquare u)
  change sourceBits x ((traceAxis steps (point.1, point.2.1, ())).1,
    (traceAxis steps (point.2.2.1, point.2.2.2, ())).1) = sourceBits x (u.1, v.1)
  have left : (traceAxis steps (point.1, point.2.1, ())).1 = u.1 := by
    rw [traceAxis_decode]
    exact (decodeSymmetricAxis_coordinate steps point).symm
  have right : (traceAxis steps (point.2.2.1, point.2.2.2, ())).1 = v.1 := by
    rw [traceAxis_decode]
    change _ = (decodeSymmetricAxis steps (swapFoldedSquare u)).1
    rw [decodeSymmetricAxis_coordinate steps (swapFoldedSquare u)]
    simp only [swapFoldedSquare, u, decodeSymmetricAxis_payload]
  rw [left, right]

private theorem baseIndex_fits (a : Bool) : baseIndex a < 2 := by cases a <;> decide

theorem axisIndex_surjective {Axis : Type} (index : Axis → Nat) {width : Nat}
    (covers : ∀ i < width, ∃ a, index a = i) (steps : List FoldStep) :
    ∀ i < steps.length + width, ∃ a, axisIndex index steps a = i := by
  induction steps with
  | nil =>
    intro i fits
    obtain ⟨a, eq⟩ := covers i (by simpa only [List.length_nil, Nat.zero_add] using fits)
    exact ⟨a, eq⟩
  | cons step rest ih =>
    intro i fits
    cases i with
    | zero => exact ⟨none, rfl⟩
    | succ i =>
      have inner : i < rest.length + width := by simp only [List.length_cons] at fits; omega
      obtain ⟨a, eq⟩ := ih i inner
      exact ⟨some a, congrArg (· + 1) eq⟩

theorem squareAxis_surjective (steps : List FoldStep) :
    ∀ i < steps.length + (steps.length + 2), ∃ a, axisIndex (axisIndex baseIndex steps) steps a = i := by
  apply axisIndex_surjective _ (axisIndex_surjective _ ?_ steps) steps
  intro i fits
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem labelBits_axis (x : Tucker.Instance) (p : Bits) (width : x.labeling.outputWidth = 2)
    (axis : FoldedAxes (FoldedAxes Bool (squarePlan x).steps) (squarePlan x).steps) :
    let steps := (squarePlan x).steps
    let slot := axisIndex (axisIndex baseIndex steps) steps axis
    (labelBits (x, p))[slot]?.getD false =
      foldSquareLabel (sourceSign x) steps (squarePoint x (decodeSlots (gridBounds x) p)) axis := by
  let plan := squarePlan x
  let steps := plan.steps
  let point := squarePoint x (decodeSlots (gridBounds x) p)
  let yPoint := swapFoldedSquare point
  let traceY := traceAxis steps (yPoint.1, yPoint.2.1, ())
  let labels (u : Nat) := traceY.2.foldr decorate (sourceLabels x (u, traceY.1))
  have each (u : Nat) : (labels u).length = steps.length + 2 := by
    simp only [labels, decorations_length, traceY, traceAxis_length, sourceLabels, BooleanCircuit.eval_length, width]
  have indexFits := axisIndex_fits baseIndex_fits steps
  have outer := traceAxis_label (axisIndex baseIndex steps) labels each indexFits steps (point.1, point.2.1, ()) axis
  have inner (u : Nat) (a : FoldedAxes Bool steps) : (labels u)[axisIndex baseIndex steps a]?.getD false =
      symmetricAxisLabel (fun q => sourceSign x (q.2.2, q.1)) steps (yPoint.1, yPoint.2.1, u) a := by
    rw [symmetricAxisLabel_payload (fun v u => sourceSign x (u, v))]
    exact traceAxis_label baseIndex (fun v => sourceLabels x (u, v))
      (by intro v; simp [sourceLabels, BooleanCircuit.eval_length, width]) baseIndex_fits steps
      (yPoint.1, yPoint.2.1, ()) a
  change (labelBits (x, p))[axisIndex (axisIndex baseIndex steps) steps axis]?.getD false = _
  have flattened : ∀ a b : List Decoration, ∀ bits : Bits, (a ++ b).foldr decorate bits = a.foldr decorate (b.foldr decorate bits) :=
    fun a b bits => List.foldr_append
  dsimp only [labelBits]
  rw [flattened]
  change ((traceAxis steps (point.1, point.2.1, ())).2.foldr decorate
    (labels (traceAxis steps (point.1, point.2.1, ())).1))[axisIndex (axisIndex baseIndex steps) steps axis]?.getD false = _
  rw [outer]
  change _ = foldSquareLabel (sourceSign x) steps point axis
  let innerAt (u : Nat) (other : Nat × List Nat) :=
    symmetricAxisLabel (fun r => sourceSign x (r.2.2, r.1)) steps (other.1, other.2, u)
  change _ = symmetricAxisLabel (fun q => innerAt q.1 q.2.2) steps point axis
  rw [symmetricAxisLabel_payload innerAt steps point axis]
  exact congrArg (fun f => symmetricAxisLabel f steps (point.1, point.2.1, ()) axis) <|
    funext fun q => funext fun a => inner q.1 a

end TFNP.StrongTuckerFolding
