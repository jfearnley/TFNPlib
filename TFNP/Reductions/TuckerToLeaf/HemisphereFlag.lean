import TFNP.Reductions.TuckerToLeaf.Refinement

/-!
# Carrier hemispheres of the refined Tucker box

On the boundary, the `d`-dimensional sphere is the boundary of the
sub-box obtained by fixing every coordinate above `d` at its midpoint.
The two hemispheres use the two sides of coordinate `d`. A unit simplex
cannot straddle an integer midpoint plane in its relative interior.

## References

Prescott and Su, Sections 2 and 3 of
[A constructive proof of Ky Fan's generalization of Tucker's lemma](https://doi.org/10.1016/j.jcta.2004.12.005).
-/

namespace TFNP.Tucker

/-- The extreme coordinates of a simplex on an axis and the midpoint of the full axis. -/
structure AxisSpan where
  lower : Nat
  upper : Nat
  middle : Nat
  deriving DecidableEq, Repr

def AxisSpan.Valid (axis : AxisSpan) : Prop :=
  0 < axis.middle ∧ axis.lower ≤ axis.upper ∧ axis.upper ≤ 2 * axis.middle ∧ axis.upper ≤ axis.lower + 1

def AxisSpan.wall (axis : AxisSpan) : Bool := axis.upper == 0 || axis.lower == 2 * axis.middle

def AxisSpan.side (axis : AxisSpan) : Option Bool :=
  if axis.lower < axis.middle then some false
  else if axis.middle < axis.upper then some true
  else none

def AxisSpan.reflect (axis : AxisSpan) : AxisSpan :=
  ⟨2 * axis.middle - axis.upper, 2 * axis.middle - axis.lower, axis.middle⟩

theorem AxisSpan.reflect_valid (axis : AxisSpan) (h : axis.Valid) : axis.reflect.Valid := by
  obtain ⟨pos, lo, hi, unit⟩ := h
  simp only [Valid, reflect]
  omega

theorem AxisSpan.wall_reflect (axis : AxisSpan) (h : axis.Valid) : axis.reflect.wall = axis.wall := by
  obtain ⟨_, lo, hi, _⟩ := h
  apply Bool.eq_iff_iff.mpr
  simp only [wall, reflect, Bool.or_eq_true, beq_iff_eq]
  omega

theorem AxisSpan.side_reflect (axis : AxisSpan) (h : axis.Valid) :
    axis.reflect.side = axis.side.map Bool.not := by
  obtain ⟨_, lo, hi, unit⟩ := h
  simp only [side, reflect]
  have mirroredLow : 2 * axis.middle - axis.upper < axis.middle ↔ axis.middle < axis.upper := by omega
  have mirroredHigh : axis.middle < 2 * axis.middle - axis.lower ↔ axis.lower < axis.middle := by omega
  simp only [mirroredLow, mirroredHigh]
  by_cases low : axis.lower < axis.middle
  · have notHigh : ¬axis.middle < axis.upper := by omega
    simp [low, notHigh]
  · by_cases high : axis.middle < axis.upper <;> simp [low, high]

theorem AxisSpan.wall_has_side (axis : AxisSpan) (h : axis.Valid) (wall : axis.wall = true) :
    axis.side ≠ none := by
  obtain ⟨pos, lo, hi, _⟩ := h
  simp only [AxisSpan.wall, Bool.or_eq_true, beq_iff_eq] at wall
  obtain low | high := wall
  · have left : axis.lower < axis.middle := by omega
    simp [side, left]
  · have notLeft : ¬axis.lower < axis.middle := by omega
    have right : axis.middle < axis.upper := by omega
    simp [side, notLeft, right]

def farthestSide : List AxisSpan → Option (Nat × Bool)
  | [] => none
  | axis :: rest =>
    match farthestSide rest with
    | some (i, s) => some (i + 1, s)
    | none => axis.side.map fun s => (0, s)

/-- `none` denotes the full box. A boundary carrier records dimension and hemisphere sign. -/
def boundaryCarrier (axes : List AxisSpan) : Option (Nat × Bool) :=
  if axes.any AxisSpan.wall then farthestSide axes else none

theorem farthestSide_none (axes : List AxisSpan) :
    farthestSide axes = none ↔ ∀ axis ∈ axes, axis.side = none := by
  induction axes with
  | nil => simp [farthestSide]
  | cons axis rest ih =>
    simp only [farthestSide, List.forall_mem_cons, ← ih]
    cases h : farthestSide rest with
    | none => cases axis.side <;> simp
    | some pair => cases pair; simp

theorem boundaryCarrier_some (axes : List AxisSpan) (valid : ∀ span ∈ axes, span.Valid)
    (boundary : axes.any AxisSpan.wall = true) : ∃ d sign, boundaryCarrier axes = some (d, sign) := by
  obtain ⟨axis, ha, wall⟩ := List.any_eq_true.mp boundary
  have existsSide : farthestSide axes ≠ none := fun h =>
    axis.wall_has_side (valid axis ha) wall ((farthestSide_none axes).mp h axis ha)
  simp only [boundaryCarrier, boundary, ↓reduceIte]
  cases side : farthestSide axes with
  | none => exact (existsSide side).elim
  | some pair => exact ⟨pair.1, pair.2, rfl⟩

theorem farthestSide_spec {axes : List AxisSpan} {d : Nat} {sign : Bool}
    (side : farthestSide axes = some (d, sign)) :
    (∃ h : d < axes.length, (axes[d]'h).side = some sign) ∧
      ∀ j (fits : j < axes.length), d < j → (axes[j]'fits).side = none := by
  induction axes generalizing d with
  | nil => simp [farthestSide] at side
  | cons axis rest ih =>
    simp only [farthestSide] at side
    generalize h : farthestSide rest = endOfRest at side
    cases endOfRest with
    | none =>
      cases endSide : axis.side with
      | none => simp [endSide] at side
      | some s =>
        simp only [endSide, Option.map_some, Option.some.injEq, Prod.mk.injEq] at side
        obtain ⟨rfl, rfl⟩ := side
        refine ⟨⟨by simp, endSide⟩, ?_⟩
        intro j fits above
        cases j with
        | zero => omega
        | succ j => exact (farthestSide_none rest).mp h _ (List.getElem_mem (by simpa using fits : j < rest.length))
    | some pair =>
      rcases pair with ⟨index, s⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at side
      obtain ⟨rfl, rfl⟩ := side
      obtain ⟨⟨hi, chosen⟩, above⟩ := ih h
      refine ⟨⟨by simp [hi], chosen⟩, ?_⟩
      intro j fits after
      cases j with
      | zero => omega
      | succ j => exact above j (by simpa using fits) (by omega)

private theorem farthestSide_reflect (axes : List AxisSpan) (valid : ∀ span ∈ axes, span.Valid) :
    farthestSide (axes.map AxisSpan.reflect) = (farthestSide axes).map (fun (d, sign) => (d, !sign)) := by
  induction axes with
  | nil => rfl
  | cons axis rest ih =>
    simp only [List.map_cons, farthestSide, ih (fun a h => valid a (by simp [h])),
      axis.side_reflect (valid axis (by simp))]
    cases farthestSide rest with
    | none => cases axis.side <;> rfl
    | some pair => cases pair; rfl

theorem boundaryCarrier_reflect (axes : List AxisSpan) (valid : ∀ span ∈ axes, span.Valid) :
    boundaryCarrier (axes.map AxisSpan.reflect) = (boundaryCarrier axes).map (fun (d, sign) => (d, !sign)) := by
  have sameBoundary : (axes.map AxisSpan.reflect).any AxisSpan.wall = axes.any AxisSpan.wall := by
    induction axes with
    | nil => rfl
    | cons axis rest ih =>
      simp only [List.map_cons, List.any_cons, axis.wall_reflect (valid axis (by simp)),
        ih (fun a h => valid a (by simp [h]))]
  simp only [boundaryCarrier, sameBoundary, farthestSide_reflect axes valid]
  split <;> rfl

end TFNP.Tucker
