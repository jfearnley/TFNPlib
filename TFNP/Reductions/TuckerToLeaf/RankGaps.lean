import TFNP.Reductions.TuckerToLeaf.StationaryAxes

/-! # Rank increases across the steps of a Kuhn face -/

namespace TFNP.Tucker

/-- A vertex's rank is the sum of its coordinates. -/
def faceSteps (face : LatticeFace) : List Nat :=
  (face.zip face.tail).map fun (p, q) => q.sum - p.sum

theorem faceSteps_length (face : LatticeFace) : (faceSteps face).length = faceDimension face := by
  simp [faceSteps, faceDimension, List.length_zip, List.length_tail]

theorem faceSteps_at {face : LatticeFace} (i : Nat) (fits : i + 1 < face.length) :
    (faceSteps face)[i]'(by rw [faceSteps_length]; unfold faceDimension; omega) =
      face[i+1].sum - (face[i]'(by omega)).sum := by
  simp only [faceSteps, List.getElem_map, List.getElem_zip, List.getElem_tail]

private theorem faceSteps_pos {face : LatticeFace} (ordered : face.IsChain PointBelow) :
    ∀ s ∈ faceSteps face, 0 < s := by
  intro s member
  obtain ⟨i, fits, rfl⟩ := List.mem_iff_getElem.mp member
  have next : i + 1 < face.length := by
    rw [faceSteps_length] at fits
    unfold faceDimension at fits
    omega
  rw [faceSteps_at i next]
  exact Nat.sub_pos_of_lt ((List.isChain_iff_getElem.mp ordered) i next).sum_lt

theorem faceSteps_sum_eq {face : LatticeFace} (ordered : face.IsChain PointBelow) :
    (faceSteps face).sum + (face.headD []).sum = (face.getLastD []).sum := by
  induction face with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => simp [faceSteps]
    | cons q tail =>
      obtain ⟨pq, ordered⟩ := List.isChain_cons_cons.mp ordered
      have last : (p :: q :: tail).getLastD [] = (q :: tail).getLastD [] := by cases tail <;> rfl
      have previous := ih ordered
      have upwards := pq.sum_lt
      rw [last]
      change (q.sum - p.sum) + (faceSteps (q :: tail)).sum + p.sum = _
      change (faceSteps (q :: tail)).sum + q.sum = _ at previous
      omega

private theorem step_sum_lower {steps : List Nat} (positive : ∀ s ∈ steps, 0 < s) : steps.length ≤ steps.sum := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    have head := positive s (by simp)
    have tail := ih fun v hv => positive v (by simp [hv])
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem step_le_two {steps : List Nat} (positive : ∀ s ∈ steps, 0 < s)
    (budget : steps.sum ≤ steps.length + 1) : ∀ s ∈ steps, s ≤ 2 := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    have head := positive s (by simp)
    have tail : ∀ v ∈ rest, 0 < v := fun v hv => positive v (by simp [hv])
    have lower := step_sum_lower tail
    simp only [List.sum_cons, List.length_cons] at budget
    intro k inList
    rcases List.mem_cons.mp inList with rfl | later
    · omega
    · exact ih tail (by omega) k later

private theorem step_sum_add_gaps {steps : List Nat} (small : ∀ s ∈ steps, s = 1 ∨ s = 2) :
    steps.sum = steps.length + (steps.filter (· == 2)).length := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    have other := ih fun v hv => small v (by simp [hv])
    rcases small s (by simp) with rfl | rfl <;> simp [other] <;> omega

/-- A face one dimension below its carrier has unit steps, with at most one step of size
two. The larger step occurs exactly when the rise reaches the carrier dimension. -/
theorem faceSteps_codim_one {bounds : List Nat} {face : LatticeFace} (good : faceValid bounds face = true)
    (codim : faceDimension face + 1 = (faceCarrier bounds face).1) :
    (∀ step ∈ faceSteps face, step = 1 ∨ step = 2) ∧
      (faceSteps face).filter (· == 2) =
        if (face.getLastD []).sum = (face.headD []).sum + (faceCarrier bounds face).1 then [2] else [] := by
  have ordered := faceValid_ordered _ _ good
  have counts := faceSteps_length face
  have rise := faceSteps_sum_eq ordered
  have budget := faceValid_rank_budget _ _ good
  have positive := faceSteps_pos ordered
  have uptoTwo := step_le_two positive (by omega)
  have small : ∀ step ∈ faceSteps face, step = 1 ∨ step = 2 := fun step mem => by
    have lo := positive step mem
    have hi := uptoTwo step mem
    omega
  refine ⟨small, ?_⟩
  have total := step_sum_add_gaps small
  split
  · rename_i highest
    have one : ((faceSteps face).filter (· == 2)).length = 1 := by omega
    obtain ⟨step, eq⟩ := List.length_eq_one_iff.mp one
    have two : step ∈ (faceSteps face).filter (· == 2) := by simp [eq]
    rw [beq_iff_eq.mp (List.mem_filter.mp two).2] at eq
    exact eq
  · rename_i less
    apply List.length_eq_zero_iff.mp
    omega

/-- When the rise reaches the carrier dimension, exactly one adjacent pair skips a rank. -/
theorem faceSteps_unique_gap {bounds : List Nat} {face : LatticeFace} (good : faceValid bounds face = true)
    (codim : faceDimension face + 1 = (faceCarrier bounds face).1)
    (highest : (face.getLastD []).sum = (face.headD []).sum + (faceCarrier bounds face).1) :
    ∃ (i : Nat) (fits : i+1 < face.length),
      face[i+1].sum = (face[i]'(by omega)).sum + 2 ∧
        ∀ j (hj : j+1 < face.length), face[j+1].sum = (face[j]'(by omega)).sum + 2 → j = i := by
  let steps := faceSteps face
  let keys := (List.finRange steps.length).filter fun i => steps.get i == 2
  have eq := (faceSteps_codim_one good codim).2
  simp only [highest, ↓reduceIte] at eq
  have one : keys.length = 1 := by
    change ((List.finRange steps.length).filter ((· == 2) ∘ steps.get)).length = 1
    rw [← List.countP_eq_length_filter, ← List.countP_map, List.map_get_finRange, List.countP_eq_length_filter]
    change ((faceSteps face).filter (· == 2)).length = 1
    rw [eq]
    rfl
  obtain ⟨only, single⟩ := List.length_eq_one_iff.mp one
  have included : only ∈ keys := by simp [single]
  have two := beq_iff_eq.mp (List.mem_filter.mp included).2
  have fits : only.val < face.length - 1 := calc
    only.val < (faceSteps face).length := only.isLt
    _ = face.length - 1 := faceSteps_length face
  have next : only.val + 1 < face.length := by omega
  change (faceSteps face)[only.val]'only.isLt = 2 at two
  rw [faceSteps_at only.val next] at two
  refine ⟨only.val, next, by omega, ?_⟩
  intro j hj rank
  have jfit : j < steps.length := by
    change j < (faceSteps face).length
    rw [faceSteps_length, faceDimension]
    omega
  let key : Fin steps.length := ⟨j, jfit⟩
  have member : key ∈ keys := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange key, beq_iff_eq.mpr ?_⟩
    change (faceSteps face)[j]'jfit = 2
    rw [faceSteps_at j hj, rank]
    omega
  rw [single, List.mem_singleton] at member
  exact congrArg Fin.val member

end TFNP.Tucker
