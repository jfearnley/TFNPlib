import TFNP.Reductions.TuckerToLeaf.CarrierIncidence

/-! # Count the axes available to extend a Kuhn face -/

namespace TFNP.Tucker

def AxisSpan.stationary (axis : AxisSpan) : Bool := axis.lower == axis.upper

def stationaryAxes (axes : List AxisSpan) : List (Fin axes.length) :=
  (List.finRange axes.length).filter fun i => (axes.get i).stationary

theorem stationaryAxes_length (axes : List AxisSpan) :
    (stationaryAxes axes).length = (axes.filter AxisSpan.stationary).length := by
  change ((List.finRange axes.length).filter (AxisSpan.stationary ∘ axes.get)).length = _
  rw [← List.countP_eq_length_filter, ← List.countP_map, List.map_get_finRange, List.countP_eq_length_filter]

theorem mem_stationaryAxes {axes : List AxisSpan} (i : Fin axes.length) :
    i ∈ stationaryAxes axes ↔ (axes.get i).stationary = true := by
  simp [stationaryAxes]

theorem stationaryAxes_nodup (axes : List AxisSpan) : (stationaryAxes axes).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange _)

theorem AxisSpan.stationary_of_wall {axis : AxisSpan} (h : axis.Valid)
    (wall : axis.wall = true) : axis.stationary = true := by
  obtain ⟨_, lo, hi, _⟩ := h
  simp only [AxisSpan.wall, Bool.or_eq_true, beq_iff_eq] at wall
  rw [AxisSpan.stationary, beq_iff_eq]
  omega

theorem AxisSpan.center_of_no_side {axis : AxisSpan} (h : axis.Valid) (side : axis.side = none) :
    axis.lower = axis.middle ∧ axis.upper = axis.middle := by
  have ordered := h.2.1
  unfold AxisSpan.side at side
  split at side <;> try contradiction
  split at side <;> try contradiction
  omega

private theorem stationary_add_rise (axes : List AxisSpan) (valid : ∀ a ∈ axes, a.Valid) :
    (axes.filter AxisSpan.stationary).length + (axes.map AxisSpan.upper).sum =
      axes.length + (axes.map AxisSpan.lower).sum := by
  induction axes with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨_, ascending, _, unit⟩ := valid a (by simp)
    have tail := ih (fun a h => valid a (List.mem_cons_of_mem _ h))
    by_cases equal : a.lower = a.upper <;>
      simp only [List.filter_cons, AxisSpan.stationary, beq_iff_eq, equal, ↓reduceIte,
        List.length_cons, List.map_cons, List.sum_cons] <;> omega

private theorem endpoints_sum (bounds first last : List Nat) (lower : first.length = bounds.length)
    (upper : last.length = bounds.length) :
    ((axisSpans bounds first last).map AxisSpan.lower).sum = first.sum ∧
      ((axisSpans bounds first last).map AxisSpan.upper).sum = last.sum := by
  induction bounds generalizing first last with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp lower
    obtain rfl := List.length_eq_zero_iff.mp upper
    exact ⟨rfl, rfl⟩
  | cons b bounds ih =>
    cases first with
    | nil => simp at lower
    | cons p ps =>
      cases last with
      | nil => simp at upper
      | cons q qs =>
        obtain ⟨lo, hi⟩ := ih ps qs (by simpa using lower) (by simpa using upper)
        simp only [axisSpans, List.zip_cons_cons, List.zipWith_cons_cons, List.map_cons, List.sum_cons] at lo hi ⊢
        exact ⟨congrArg (p + ·) lo, congrArg (q + ·) hi⟩

private theorem sum_ends (bounds : List Nat) (face : LatticeFace) (good : faceValid bounds face = true) :
    ((faceSpans bounds face).map AxisSpan.lower).sum = (face.headD []).sum ∧
      ((faceSpans bounds face).map AxisSpan.upper).sum = (face.getLastD []).sum := by
  have nonempty := faceValid_nonempty bounds face good
  exact endpoints_sum _ _ _ (faceValid_point bounds face good _ (faceHead_mem face nonempty)).length_eq
    (faceValid_point bounds face good _ (faceLast_mem face nonempty)).length_eq

/-- In the box, the number of stationary axes is the dimension minus the rise of the chain. -/
theorem stationary_axes_balance {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) :
    ((faceSpans bounds face).filter AxisSpan.stationary).length + (face.getLastD []).sum =
      bounds.length + (face.headD []).sum := by
  have h := stationary_add_rise _ (faceValid_spans bounds face good)
  rw [faceSpans_length bounds face good, (sum_ends _ _ good).1, (sum_ends _ _ good).2] at h
  exact h

theorem boundary_axes_spec {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) {d : Nat} {sign : Bool}
    (carrier : faceCarrier bounds face = (d, sign)) (wall : d < bounds.length) :
    farthestSide (faceSpans bounds face) = some (d, sign) ∧
      ∃ (j : Nat) (inside : j < (faceSpans bounds face).length), j ≤ d ∧
        ((faceSpans bounds face)[j]'inside).wall = true := by
  have small : (faceCarrier bounds face).1 < bounds.length := by rw [carrier]; exact wall
  obtain ⟨pair, boundary⟩ := Option.ne_none_iff_exists'.mp ((faceCarrier_nonempty_boundary good).mpr small)
  have eq : pair = (d, sign) := by simpa [faceCarrier, boundary] using carrier
  have far : farthestSide (faceSpans bounds face) = some (d, sign) := by
    unfold boundaryCarrier at boundary
    split at boundary
    · rwa [eq] at boundary
    · contradiction
  refine ⟨far, ?_⟩
  have onWall : (faceSpans bounds face).any AxisSpan.wall = true := by
    by_contra! no
    simp [boundaryCarrier, Bool.eq_false_iff.mpr no] at boundary
  obtain ⟨axis, member, yes⟩ := List.any_eq_true.mp onWall
  obtain ⟨j, inside, rfl⟩ := List.mem_iff_getElem.mp member
  refine ⟨j, inside, ?_, yes⟩
  by_contra! after
  exact AxisSpan.wall_has_side _ (faceValid_spans bounds face good _ (List.getElem_mem inside)) yes
    ((farthestSide_spec far).2 j inside after)

/-- Only the axes through the carrier index contribute to the rise of a boundary face. -/
theorem stationary_boundary_axes_balance {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) {d : Nat} {sign : Bool}
    (carrier : faceCarrier bounds face = (d, sign)) (wall : d < bounds.length) :
    (((faceSpans bounds face).take (d+1)).filter AxisSpan.stationary).length + (face.getLastD []).sum =
      d + 1 + (face.headD []).sum := by
  let axes := faceSpans bounds face
  have centered : ∀ a ∈ axes.drop (d+1), a.lower = a.upper := by
    intro a member
    obtain ⟨i, fits, rfl⟩ := List.mem_iff_getElem.mp member
    rw [List.getElem_drop]
    have h := (farthestSide_spec (boundary_axes_spec good carrier wall).1).2 (d+1+i) (by
      change d+1+i < axes.length
      rw [List.length_drop] at fits
      omega) (by omega)
    obtain ⟨lower, upper⟩ := AxisSpan.center_of_no_side
      (faceValid_spans bounds face good _ (List.getElem_mem _)) h
    exact lower.trans upper.symm
  have allStationary : (axes.drop (d+1)).filter AxisSpan.stationary = axes.drop (d+1) :=
    List.filter_eq_self.mpr fun a ha => beq_iff_eq.mpr (centered a ha)
  have total := stationary_axes_balance good
  change (axes.filter AxisSpan.stationary).length + _ = _ at total
  have separate := List.take_append_drop (d+1) axes
  rw [← separate, List.filter_append, List.length_append, allStationary, List.length_drop,
    faceSpans_length bounds face good] at total
  change ((axes.take (d+1)).filter AxisSpan.stationary).length + _ = _
  omega

theorem full_boundary_stationary_axes {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (full : faceDimension face = (faceCarrier bounds face).1)
    (wall : faceDimension face < bounds.length) :
    (((faceSpans bounds face).take (faceDimension face + 1)).filter AxisSpan.stationary).length = 1 := by
  have carrier : faceCarrier bounds face = (faceDimension face, (faceCarrier bounds face).2) :=
    Prod.ext full.symm rfl
  have count := stationary_boundary_axes_balance good carrier wall
  have rise := rank_span_ge_dimension face (faceValid_ordered bounds face good)
  have budget := faceValid_rank_budget bounds face good
  rw [← full] at budget
  change (face.headD []).sum + faceDimension face ≤ (face.getLastD []).sum at rise
  omega

/-- In a full boundary face there is a unique stationary axis through the carrier index,
and this axis is on a wall of the box. -/
theorem full_boundary_unique_wall {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (full : faceDimension face = (faceCarrier bounds face).1)
    (wall : faceDimension face < bounds.length) :
    ∃ (j : Nat) (hj : j < (faceSpans bounds face).length), j ≤ faceDimension face ∧
      ((faceSpans bounds face)[j]'hj).wall = true ∧
      ∀ i (hi : i < (faceSpans bounds face).length), i ≤ faceDimension face →
        ((faceSpans bounds face)[i]'hi).stationary = true → i = j := by
  let axes := faceSpans bounds face
  let d := faceDimension face
  let lower := axes.take (d+1)
  let indices := stationaryAxes lower
  have carrier : faceCarrier bounds face = (d, (faceCarrier bounds face).2) := Prod.ext full.symm rfl
  obtain ⟨_, j, hj, rank, selected⟩ := boundary_axes_spec good carrier wall
  have rise : lower.length = d+1 := by
    simp only [lower, List.length_take, axes, faceSpans_length _ _ good]
    exact min_eq_left (Nat.succ_le_of_lt wall)
  have count : indices.length = 1 := by
    change (stationaryAxes lower).length = 1
    rw [stationaryAxes_length]
    exact full_boundary_stationary_axes good full wall
  obtain ⟨only, single⟩ := List.length_eq_one_iff.mp count
  have listed (i : Nat) (hi : i < axes.length) (di : i ≤ d) (fixed : (axes[i]'hi).stationary = true) :
      i = only.val := by
    let index : Fin lower.length := ⟨i, by rw [rise]; omega⟩
    have included : index ∈ indices := by
      apply (mem_stationaryAxes index).mpr
      change (lower[i]'index.isLt).stationary = true
      simpa only [lower, List.getElem_take] using fixed
    rw [single, List.mem_singleton] at included
    exact congrArg Fin.val included
  have jSame := listed j hj rank (AxisSpan.stationary_of_wall
    (faceValid_spans _ _ good _ (List.getElem_mem hj)) selected)
  exact ⟨j, hj, rank, selected, fun i hi di fixed => (listed i hi di fixed).trans jSame.symm⟩

end TFNP.Tucker
