import TFNP.Reductions.TuckerToLeaf.FaceRecovery
import TFNP.Reductions.TuckerToLeaf.FaceSymmetry

/-! # Carrier incidences of lattice faces -/

namespace TFNP.Tucker

theorem faceCarrier_nonempty_boundary {bounds : List Nat} {face : LatticeFace}
    (valid : faceValid bounds face = true) :
    boundaryCarrier (faceSpans bounds face) ≠ none ↔ (faceCarrier bounds face).1 < bounds.length := by
  cases h : boundaryCarrier (faceSpans bounds face) with
  | none => simp [faceCarrier, h]
  | some pair =>
    have farthest : farthestSide (faceSpans bounds face) = some pair := by
      unfold boundaryCarrier at h
      split at h <;> simp_all
    obtain ⟨⟨lt, _⟩, _⟩ := farthestSide_spec farthest
    simp only [faceSpans_length bounds face valid] at lt
    simp [faceCarrier, h, lt]

theorem faceCarrier_dim_ge (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    faceDimension face ≤ (faceCarrier bounds face).1 := by
  have lower := rank_span_ge_dimension face (faceValid_ordered bounds face valid)
  have upper := faceValid_rank_budget bounds face valid
  unfold faceDimension
  omega

theorem faceCarrier_top {bounds : List Nat} {face : LatticeFace} (valid : faceValid bounds face = true)
    (rank : (faceCarrier bounds face).1 = bounds.length) : faceCarrier bounds face = (bounds.length, true) := by
  have h : boundaryCarrier (faceSpans bounds face) = none := by
    by_contra no
    have lt := (faceCarrier_nonempty_boundary valid).mp no
    omega
  simp [faceCarrier, h]

theorem faceCarrier_reflect_boundary {bounds : List Nat} {face : LatticeFace} (valid : faceValid bounds face = true)
    (wall : (faceCarrier bounds face).1 < bounds.length) :
    faceCarrier bounds (reflectFace bounds face) = ((faceCarrier bounds face).1, !(faceCarrier bounds face).2) := by
  have found := (faceCarrier_nonempty_boundary valid).mpr wall
  unfold faceCarrier
  rw [boundaryCarrier_reflectFace bounds face valid]
  cases h : boundaryCarrier (faceSpans bounds face) with
  | none => contradiction
  | some pair => cases pair; rfl

theorem faceCarrier_canonical {bounds : List Nat} {face : LatticeFace} (valid : faceValid bounds face = true) :
    faceCarrier bounds (canonicalFace bounds face) = ((faceCarrier bounds face).1, true) := by
  by_cases pos : (faceCarrier bounds face).2 = true
  · rw [canonicalFace, ite_eq_left pos]
    exact Prod.ext rfl pos
  · have le := faceCarrier_dimension_le bounds face valid
    have lt : (faceCarrier bounds face).1 < bounds.length := by
      by_contra! h
      exact pos (congrArg Prod.snd (faceCarrier_top valid (by omega)))
    simp [canonicalFace, pos, faceCarrier_reflect_boundary valid lt]

theorem canonicalFace_twice {bounds : List Nat} {face : LatticeFace} (valid : faceValid bounds face = true) :
    canonicalFace bounds (canonicalFace bounds face) = canonicalFace bounds face := by
  have pos := congrArg Prod.snd (faceCarrier_canonical valid)
  exact ite_eq_left pos

theorem canonicalFace_dim (bounds : List Nat) (face : LatticeFace) :
    faceDimension (canonicalFace bounds face) = faceDimension face := by
  simp only [canonicalFace]
  split <;> simp [faceDimension, reflectFace_length]

theorem faceHead_mem (face : LatticeFace) (nonempty : face ≠ []) : face.headD [] ∈ face := by
  cases face <;> simp_all

theorem faceLast_mem (face : LatticeFace) (nonempty : face ≠ []) : face.getLastD [] ∈ face := by
  cases face with
  | nil => contradiction
  | cons p rest => rw [List.getLastD_cons]; exact List.getLastD_mem_cons

theorem faceSpans_at (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true)
    (j : Nat) (hj : j < bounds.length) :
    (faceSpans bounds face)[j]'(faceSpans_length bounds face valid ▸ hj) =
      ⟨(face.headD [])[j]'(by rwa [(faceValid_point bounds face valid _ (faceHead_mem face (faceValid_nonempty bounds face valid))).length_eq]),
        (face.getLastD [])[j]'(by rwa [(faceValid_point bounds face valid _ (faceLast_mem face (faceValid_nonempty bounds face valid))).length_eq]),
        bounds[j]⟩ := by
  simp only [faceSpans, axisSpans, List.getElem_zipWith, List.getElem_zip]

theorem point_between_spans (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true)
    (p : LatticePoint) (hp : p ∈ face) (j : Nat) (hj : j < bounds.length) :
    let axis := (faceSpans bounds face)[j]'(faceSpans_length bounds face valid ▸ hj)
    let coordinate := p[j]'(by rwa [(faceValid_point bounds face valid p hp).length_eq])
    axis.lower ≤ coordinate ∧ coordinate ≤ axis.upper := by
  obtain ⟨lo, hi⟩ := boundsBetweenEndpoints face (faceValid_ordered bounds face valid) p hp
  rw [faceSpans_at bounds face valid j hj]
  exact ⟨lo.get _ _, hi.get _ _⟩

private theorem AxisSpan.side_nested {small large : AxisSpan} (hv : large.Valid)
    (mid : small.middle = large.middle) (lo : large.lower ≤ small.lower) (hi : small.upper ≤ large.upper)
    {sign : Bool} (side : small.side = some sign) : large.side = some sign := by
  have unit := hv.2.2.2
  by_cases low : small.lower < small.middle
  · have largeLow : large.lower < large.middle := by omega
    simpa [AxisSpan.side, largeLow, low] using side
  · by_cases high : small.middle < small.upper
    · have largeHigh : large.middle < large.upper := by omega
      have largeLow : ¬large.lower < large.middle := by omega
      simpa [AxisSpan.side, largeLow, largeHigh, low, high] using side
    · simp [AxisSpan.side, low, high] at side

theorem faceSpans_sublist (bounds : List Nat) (larger smaller : LatticeFace)
    (validL : faceValid bounds larger = true) (validS : faceValid bounds smaller = true)
    (sub : smaller.Sublist larger) (j : Nat) (hj : j < bounds.length) :
    let large := (faceSpans bounds larger)[j]'(faceSpans_length bounds larger validL ▸ hj)
    let small := (faceSpans bounds smaller)[j]'(faceSpans_length bounds smaller validS ▸ hj)
    small.middle = large.middle ∧ large.lower ≤ small.lower ∧ small.upper ≤ large.upper := by
  have head := faceHead_mem smaller (faceValid_nonempty bounds smaller validS)
  have last := faceLast_mem smaller (faceValid_nonempty bounds smaller validS)
  have overlapsHead := point_between_spans bounds larger validL (smaller.headD []) (sub.subset head) j hj
  have overlapsLast := point_between_spans bounds larger validL (smaller.getLastD []) (sub.subset last) j hj
  rw [faceSpans_at bounds smaller validS j hj]
  refine ⟨?_, overlapsHead.1, overlapsLast.2⟩
  rw [faceSpans_at bounds larger validL j hj]

private theorem wall_retained {small large : AxisSpan} (valid : small.Valid)
    (mid : small.middle = large.middle) (lo : large.lower ≤ small.lower) (hi : small.upper ≤ large.upper)
    (wall : large.wall = true) : small.wall = true := by
  have order := valid.2.1
  have bound := valid.2.2.1
  simp only [AxisSpan.wall, Bool.or_eq_true, beq_iff_eq] at wall ⊢
  omega

theorem faceCarrier_sublist_le (bounds : List Nat) (larger smaller : LatticeFace)
    (validL : faceValid bounds larger = true) (validS : faceValid bounds smaller = true)
    (sub : smaller.Sublist larger) :
    (faceCarrier bounds smaller).1 ≤ (faceCarrier bounds larger).1 ∧
    ((faceCarrier bounds smaller).1 = (faceCarrier bounds larger).1 →
      faceCarrier bounds smaller = faceCarrier bounds larger) := by
  let large := faceSpans bounds larger
  let small := faceSpans bounds smaller
  have lenL : large.length = bounds.length := faceSpans_length bounds larger validL
  have lenS : small.length = bounds.length := faceSpans_length bounds smaller validS
  cases carryL : boundaryCarrier large with
  | none =>
    have dim := faceCarrier_dimension_le bounds smaller validS
    change boundaryCarrier (faceSpans bounds larger) = none at carryL
    simp only [faceCarrier, carryL, Option.getD_none]
    constructor
    · exact dim
    · intro equal
      have none : boundaryCarrier (faceSpans bounds smaller) = none := by
        by_contra h
        have lt := (faceCarrier_nonempty_boundary validS).mp h
        change (faceCarrier bounds smaller).1 = bounds.length at equal
        omega
      simp [none]
  | some pair =>
    obtain ⟨d, sign⟩ := pair
    have wallL : large.any AxisSpan.wall = true := by
      unfold boundaryCarrier at carryL
      split at carryL <;> simp_all
    have farL : farthestSide large = some (d, sign) := by simpa [boundaryCarrier, wallL] using carryL
    obtain ⟨fixed, memFixed, fixedWall⟩ := List.any_eq_true.mp wallL
    obtain ⟨j, jFits, eqWall⟩ := List.mem_iff_getElem.mp memFixed
    have jBounds : j < bounds.length := lenL ▸ jFits
    obtain ⟨mid, lo, hi⟩ := faceSpans_sublist bounds larger smaller validL validS sub j jBounds
    have smallWall : (small[j]'(lenS ▸ jBounds)).wall = true := by
      apply wall_retained (faceValid_spans bounds smaller validS _ (List.getElem_mem _)) mid lo hi
      rw [eqWall]
      exact fixedWall
    have wallS : small.any AxisSpan.wall = true := List.any_eq_true.mpr ⟨_, List.getElem_mem _, smallWall⟩
    obtain ⟨e, direction, carryS⟩ := boundaryCarrier_some small (faceValid_spans bounds smaller validS) wallS
    have farS : farthestSide small = some (e, direction) := by simpa [boundaryCarrier, wallS] using carryS
    obtain ⟨⟨insideS, chosenS⟩, _⟩ := farthestSide_spec farS
    have insideBounds : e < bounds.length := lenS ▸ insideS
    obtain ⟨mid, lo, hi⟩ := faceSpans_sublist bounds larger smaller validL validS sub e insideBounds
    have chosenL : (large[e]'(lenL ▸ insideBounds)).side = some direction :=
      AxisSpan.side_nested (faceValid_spans bounds larger validL _ (List.getElem_mem _)) mid lo hi chosenS
    obtain ⟨⟨_, selectedL⟩, aboveL⟩ := farthestSide_spec farL
    have le : e ≤ d := by
      by_contra! after
      rw [aboveL e _ after] at chosenL
      contradiction
    change boundaryCarrier (faceSpans bounds larger) = some (d, sign) at carryL
    change boundaryCarrier (faceSpans bounds smaller) = some (e, direction) at carryS
    simp only [faceCarrier, carryL, carryS, Option.getD_some]
    refine ⟨le, ?_⟩
    intro equal
    cases equal
    rw [selectedL] at chosenL
    obtain rfl := Option.some.inj chosenL
    rfl

theorem facePoint_refinedBoundary (bounds : List Nat) (face : LatticeFace)
    (valid : faceValid bounds face = true) (boundary : (faceCarrier bounds face).1 < bounds.length)
    (p : LatticePoint) (hp : p ∈ face) : refinedBoundary (p.zip bounds) = true := by
  have hasWall : (faceSpans bounds face).any AxisSpan.wall = true := by
    by_contra no
    simp [faceCarrier, boundaryCarrier, no] at boundary
  obtain ⟨axis, mem, wall⟩ := List.any_eq_true.mp hasWall
  obtain ⟨j, fits, rfl⟩ := List.mem_iff_getElem.mp mem
  have jb : j < bounds.length := faceSpans_length bounds face valid ▸ fits
  have jp : j < p.length := (faceValid_point bounds face valid p hp).length_eq.symm ▸ jb
  have jzip : j < (p.zip bounds).length := by simpa [List.length_zip] using lt_min jp jb
  refine List.any_eq_true.mpr ⟨_, List.getElem_mem jzip, ?_⟩
  have within := (faceValid_point bounds face valid p hp).get jp jb
  have limits := point_between_spans bounds face valid p hp j jb
  rw [faceSpans_at bounds face valid j jb] at limits wall
  simp only [List.getElem_zip, AxisSpan.wall, Bool.or_eq_true, beq_iff_eq] at wall ⊢
  have jh : j < (face.headD []).length := (faceValid_point bounds face valid _
    (faceHead_mem face (faceValid_nonempty bounds face valid))).length_eq.symm ▸ jb
  have jl : j < (face.getLastD []).length := (faceValid_point bounds face valid _
    (faceLast_mem face (faceValid_nonempty bounds face valid))).length_eq.symm ▸ jb
  change (face.headD [])[j]'jh ≤ p[j] ∧ p[j] ≤ (face.getLastD [])[j]'jl at limits
  change p[j] ≤ 2 * bounds[j] at within
  omega

end TFNP.Tucker
