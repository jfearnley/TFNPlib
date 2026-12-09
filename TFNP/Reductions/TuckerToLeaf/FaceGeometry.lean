import TFNP.Reductions.TuckerToLeaf.HemisphereFlag
import TFNP.Reductions.TuckerToLeaf.UnitCofaces

/-! # Recognizing a Kuhn face and its carrier from its chain of lattice vertices -/

namespace TFNP.Tucker

def axisSpans (bounds : List Nat) (first last : LatticePoint) : List AxisSpan :=
  (first.zip last).zipWith (fun (lo, hi) mid => ⟨lo, hi, mid⟩) bounds

def faceSpans (bounds : List Nat) (face : LatticeFace) : List AxisSpan :=
  axisSpans bounds (face.headD []) (face.getLastD [])

def faceCarrier (bounds : List Nat) (face : LatticeFace) : Nat × Bool :=
  (boundaryCarrier (faceSpans bounds face)).getD (bounds.length, true)

def pointWithin (bounds : List Nat) (point : LatticePoint) : Bool :=
  (point.length == bounds.length) && (point.zip bounds).all (fun (v, bound) => v ≤ 2 * bound)

private def pointBelowCheck (p q : LatticePoint) : Bool :=
  (p.length == q.length) && (p.zip q).all (fun (a, b) => a ≤ b) && (p != q)

def spansValid (axis : AxisSpan) : Bool :=
  0 < axis.middle && axis.lower ≤ axis.upper && axis.upper ≤ 2 * axis.middle && axis.upper ≤ axis.lower + 1

/-- The endpoints bound all the vertices and lie in one lattice cell. -/
def faceValid (bounds : List Nat) (face : LatticeFace) : Bool :=
  !face.isEmpty && face.all (pointWithin bounds) &&
    (face.zip face.tail).all (fun (p, q) => pointBelowCheck p q) &&
    (faceSpans bounds face).all spansValid

private theorem pointBelowCheck_iff (p q : LatticePoint) : pointBelowCheck p q = true ↔ PointBelow p q := by
  simp only [pointBelowCheck, PointBelow, List.forall₂_iff_zip, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨width, coords⟩, different⟩
    exact ⟨⟨width, fun {_ _} h => coords _ h⟩, different⟩
  · rintro ⟨⟨width, coords⟩, different⟩
    exact ⟨⟨width, fun p h => coords h⟩, different⟩

private theorem checkedChain_iff (face : LatticeFace) :
    (face.zip face.tail).all (fun (p, q) => pointBelowCheck p q) = true ↔ face.IsChain PointBelow := by
  induction face with
  | nil => simp
  | cons p rest ih =>
    cases rest with
    | nil => simp
    | cons q tail =>
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, pointBelowCheck_iff,
        List.isChain_cons_cons]
      exact and_congr_right fun _ => ih

theorem faceValid_ordered (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    face.IsChain PointBelow := by
  simp only [faceValid, Bool.and_eq_true] at valid
  exact (checkedChain_iff face).mp valid.1.2

theorem faceValid_point (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true)
    (p : LatticePoint) (present : p ∈ face) : List.Forall₂ (fun v b => v ≤ 2 * b) p bounds := by
  simp only [faceValid, Bool.and_eq_true] at valid
  have good := List.all_eq_true.mp valid.1.1.2 p present
  simp only [pointWithin, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at good
  exact List.forall₂_iff_zip.mpr ⟨good.1, fun {_ _} mem => good.2 _ mem⟩

theorem faceValid_nonempty (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) : face ≠ [] := by
  intro empty
  simp [faceValid, empty] at valid

theorem faceValid_spans (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    ∀ axis ∈ faceSpans bounds face, axis.Valid := by
  simp only [faceValid, Bool.and_eq_true] at valid
  intro axis present
  have span := List.all_eq_true.mp valid.2 axis present
  simp only [spansValid, Bool.and_eq_true, decide_eq_true_eq] at span
  exact ⟨span.1.1.1, span.1.1.2, span.1.2, span.2⟩

theorem faceValid_of_parts (bounds : List Nat) (face : LatticeFace) (nonempty : face ≠ [])
    (ordered : face.IsChain PointBelow) (within : ∀ p ∈ face, List.Forall₂ (fun v b => v ≤ 2 * b) p bounds)
    (spans : ∀ span ∈ faceSpans bounds face, span.Valid) : faceValid bounds face = true := by
  simp only [faceValid, Bool.and_eq_true]
  refine ⟨⟨⟨by simpa using nonempty, ?_⟩, (checkedChain_iff face).mpr ordered⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨width, coordinates⟩ := List.forall₂_iff_zip.mp (within p hp)
    simp only [pointWithin, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
    exact ⟨width, fun pair mem => coordinates mem⟩
  · apply List.all_eq_true.mpr
    intro span hp
    obtain ⟨positive, lo, hi, unit⟩ := spans span hp
    simp [spansValid, positive, lo, hi, unit]

private theorem face_head_mem (face : LatticeFace) (nonempty : face ≠ []) : face.headD [] ∈ face := by
  cases face <;> simp_all

private theorem face_last_mem (face : LatticeFace) (nonempty : face ≠ []) : face.getLastD [] ∈ face := by
  cases face with
  | nil => contradiction
  | cons p rest =>
    rw [List.getLastD_cons]
    exact List.getLastD_mem_cons

theorem faceSpans_length (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    (faceSpans bounds face).length = bounds.length := by
  have nonempty := faceValid_nonempty bounds face valid
  have first := (faceValid_point bounds face valid _ (face_head_mem face nonempty)).length_eq
  have last := (faceValid_point bounds face valid _ (face_last_mem face nonempty)).length_eq
  simp only [faceSpans, axisSpans, List.length_zipWith, List.length_zip, first, last, min_self]

private theorem axisSpans_total (bounds : List Nat) (first last : LatticePoint)
    (firstWidth : first.length = bounds.length) (lastWidth : last.length = bounds.length) :
    let axes := axisSpans bounds first last
    (axes.map AxisSpan.lower).sum = first.sum ∧ (axes.map AxisSpan.upper).sum = last.sum := by
  induction bounds generalizing first last with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp firstWidth
    obtain rfl := List.length_eq_zero_iff.mp lastWidth
    exact ⟨rfl, rfl⟩
  | cons bound bounds ih =>
    cases first with
    | nil => simp at firstWidth
    | cons x xs =>
      cases last with
      | nil => simp at lastWidth
      | cons y ys =>
        obtain ⟨lo, hi⟩ := ih xs ys (by simpa using firstWidth) (by simpa using lastWidth)
        simp [axisSpans] at lo hi ⊢
        exact ⟨lo, hi⟩

private def growth (axis : AxisSpan) : Nat := axis.upper - axis.lower

private theorem sum_growth (axes : List AxisSpan) (valid : ∀ axis ∈ axes, axis.Valid) :
    (axes.map AxisSpan.upper).sum = (axes.map AxisSpan.lower).sum + (axes.map growth).sum := by
  induction axes with
  | nil => rfl
  | cons axis rest ih =>
    have lo := (valid axis (by simp)).2.1
    have total := ih (fun a h => valid a (by simp [h]))
    simp only [List.map_cons, List.sum_cons, growth] at total ⊢
    omega

private theorem growth_le_one (axis : AxisSpan) (valid : axis.Valid) : growth axis ≤ 1 := by
  have unit := valid.2.2.2
  unfold growth
  omega

private theorem sum_le_length (steps : List Nat) (unit : ∀ k ∈ steps, k ≤ 1) : steps.sum ≤ steps.length := by
  induction steps with
  | nil => simp
  | cons k rest ih =>
    have head := unit k (by simp)
    have tail := ih (fun k hk => unit k (by simp [hk]))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem sum_lt_length_of_zero (steps : List Nat) (unit : ∀ k ∈ steps, k ≤ 1) (zero : 0 ∈ steps) :
    steps.sum < steps.length := by
  induction steps with
  | nil => simp at zero
  | cons k rest ih =>
    have tail : ∀ k ∈ rest, k ≤ 1 := fun k hk => unit k (by simp [hk])
    have head := unit k (by simp)
    obtain equal | later := List.mem_cons.mp zero
    · subst k
      have bound := sum_le_length rest tail
      simp only [List.sum_cons, List.length_cons, Nat.zero_add]
      omega
    · have strict := ih tail later
      simp only [List.sum_cons, List.length_cons]
      omega

private theorem side_none_mid (axis : AxisSpan) (valid : axis.Valid) (side : axis.side = none) :
    axis.lower = axis.middle ∧ axis.upper = axis.middle := by
  have lo := valid.2.1
  unfold AxisSpan.side at side
  split at side <;> try contradiction
  split at side <;> try contradiction
  omega

private theorem growth_of_wall (axis : AxisSpan) (valid : axis.Valid) (wall : axis.wall = true) : growth axis = 0 := by
  simp only [AxisSpan.wall, Bool.or_eq_true, beq_iff_eq] at wall
  obtain ⟨_, lo, hi, _⟩ := valid
  unfold growth
  omega

private theorem growth_le_carrier (axes : List AxisSpan) (valid : ∀ axis ∈ axes, axis.Valid) :
    (axes.map growth).sum ≤ ((boundaryCarrier axes).getD (axes.length, true)).1 := by
  have unit : ∀ k ∈ axes.map growth, k ≤ 1 := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact growth_le_one a (valid a ha)
  by_cases wall : axes.any AxisSpan.wall = true
  · obtain ⟨d, sign, chosen⟩ := boundaryCarrier_some axes valid wall
    have side : farthestSide axes = some (d, sign) := by simpa [boundaryCarrier, wall] using chosen
    obtain ⟨⟨fits, _⟩, above⟩ := farthestSide_spec side
    obtain ⟨fixed, member, fixedWall⟩ := List.any_eq_true.mp wall
    have after (a : AxisSpan) (mem : a ∈ axes.drop (d + 1)) : a.side = none := by
      obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp mem
      rw [← eq, List.getElem_drop]
      exact above _ _ (by omega)
    have fixedBefore : fixed ∈ axes.take (d + 1) := by
      by_contra no
      have split := List.take_append_drop (d + 1) axes
      have both : fixed ∈ axes.take (d + 1) ++ axes.drop (d + 1) := by simpa only [split] using member
      have tail : fixed ∈ axes.drop (d + 1) := (List.mem_append.mp both).resolve_left no
      exact fixed.wall_has_side (valid _ member) fixedWall (after fixed tail)
    have dropsZero : ((axes.drop (d + 1)).map growth).sum = 0 := by
      apply List.sum_eq_zero_iff.mpr
      intro k hk
      obtain ⟨axis, mem, rfl⟩ := List.mem_map.mp hk
      have middle := side_none_mid axis (valid _ (List.mem_of_mem_drop mem)) (after axis mem)
      simp [growth, middle.1, middle.2]
    have small : ((axes.take (d + 1)).map growth).sum < ((axes.take (d + 1)).map growth).length := by
      apply sum_lt_length_of_zero
      · intro k hk
        exact unit k ((List.take_sublist (d + 1) axes).map growth |>.subset hk)
      · exact List.mem_map.mpr ⟨fixed, fixedBefore, growth_of_wall fixed (valid fixed member) fixedWall⟩
    have same : (axes.map growth).sum = ((axes.take (d + 1)).map growth).sum := by
      nth_rw 1 [← List.take_append_drop (d + 1) axes]
      rw [List.map_append, List.sum_append, dropsZero, Nat.add_zero]
    rw [chosen, same]
    simp only [Option.getD_some, List.length_map, List.length_take] at small ⊢
    omega
  · simpa [boundaryCarrier, wall] using sum_le_length (axes.map growth) unit

theorem faceValid_rank_budget (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    (face.getLastD []).sum ≤ (face.headD []).sum + (faceCarrier bounds face).1 := by
  have nonempty := faceValid_nonempty bounds face valid
  have first := (faceValid_point bounds face valid _ (face_head_mem face nonempty)).length_eq
  have last := (faceValid_point bounds face valid _ (face_last_mem face nonempty)).length_eq
  have ⟨totalLo, totalHi⟩ := axisSpans_total bounds (face.headD []) (face.getLastD []) first last
  have total := sum_growth (faceSpans bounds face) (faceValid_spans bounds face valid)
  have cap := growth_le_carrier (faceSpans bounds face) (faceValid_spans bounds face valid)
  rw [faceSpans, totalLo, totalHi] at total
  change (face.getLastD []).sum = (face.headD []).sum + ((faceSpans bounds face).map growth).sum at total
  rw [faceSpans_length bounds face valid, ← faceCarrier] at cap
  omega

theorem fullFace_generated (bounds : List Nat) (higher : LatticeFace) (valid : faceValid bounds higher = true)
    (long : 2 ≤ higher.length) (full : (faceCarrier bounds higher).1 = higher.length - 1)
    (i : Nat) (fits : i < higher.length) : (higher, i) ∈ unitCofaceCandidates (higher.eraseIdx i) := by
  have budget := faceValid_rank_budget bounds higher valid
  rw [full] at budget
  exact mem_unitCofaceCandidates_erase long (faceValid_ordered bounds higher valid) budget i fits

theorem faceCarrier_dimension_le (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    (faceCarrier bounds face).1 ≤ bounds.length := by
  by_cases wall : (faceSpans bounds face).any AxisSpan.wall = true
  · obtain ⟨d, sign, chosen⟩ := boundaryCarrier_some _ (faceValid_spans bounds face valid) wall
    have side : farthestSide (faceSpans bounds face) = some (d, sign) := by simpa [boundaryCarrier, wall] using chosen
    obtain ⟨⟨within, _⟩, _⟩ := farthestSide_spec side
    rw [faceSpans_length bounds face valid] at within
    simpa only [faceCarrier, chosen, Option.getD_some] using within.le
  · simp [faceCarrier, boundaryCarrier, wall]

theorem faceValid_length_le (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    face.length ≤ bounds.length + 1 := by
  have lower := rank_span_ge_dimension face (faceValid_ordered bounds face valid)
  have upper := faceValid_rank_budget bounds face valid
  have dimension := faceCarrier_dimension_le bounds face valid
  omega

end TFNP.Tucker
