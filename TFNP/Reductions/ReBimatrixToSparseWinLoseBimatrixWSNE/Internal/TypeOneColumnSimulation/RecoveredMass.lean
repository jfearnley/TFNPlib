import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.MassBounds
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Slices

/-!
# Normalization masses computed by executable recovery

The label-index equations identify the exact probabilities read by
the algorithm. Moving the selected columns before the untouched ones
does not change the total mass read from the old column enumeration.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

private theorem idxOf_of_read {α : Type} [BEq α] [LawfulBEq α] {ls : List α} {i : Nat} {a : α}
    (unique : ls.Nodup) (read : ls[i]? = some a) : ls.idxOf a = i := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp read
  rw [← same, unique.idxOf_getElem]

theorem originalRowWeight_toRat (selected : List Nat) (rows : List Unit)
    (unique : selected.Nodup) (p : Profile) {i : Nat} (hi : i < rows.length) :
    p.toRat 0 (2 * selected.length + i) = p.toRat 0 ((rowActions selected rows).idxOf (.original i)) := by
  rw [idxOf_of_read (rowActions_nodup selected rows unique) (rowActions_original _ _ _ hi)]

theorem originalRowWeights_sum (selected : List Nat) (rows : List Unit) (unique : selected.Nodup)
    (p : Profile) :
    ((List.range rows.length).map (fun i => p.toRat 0 (2 * selected.length + i))).sum =
      originalRowMass rows (fun a => p.toRat 0 ((rowActions selected rows).idxOf a)) := by
  unfold originalRowMass
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact originalRowWeight_toRat selected rows unique p (List.mem_range.mp hi)

private theorem retained_select_toRat (selected untouched : List Nat) (hs : selected.Nodup) (hu : untouched.Nodup)
    (weights : List Rational) (den : ∀ q ∈ weights, 0 < q.denominator)
    (cutoff : Rational) (cutoffDen : 0 < cutoff.denominator) {j : Nat} (hj : j ∈ selected) :
    let cs := columnActions selected untouched
    let y := fun c => (probabilityAt weights (cs.idxOf c)).toRat
    (retainedColumnWeight cutoff selected untouched weights j).toRat =
      if cutoff.toRat ≤ blockMass y j then y (.first j) else 0 := by
  dsimp only
  let k := selected.idxOf j
  let cs := columnActions selected untouched
  let q0 := probabilityAt weights (3 * k)
  let q1 := probabilityAt weights (3 * k + 1)
  have d (i : Nat) : 0 < (probabilityAt weights i).denominator := by
    unfold probabilityAt
    cases read : weights[i]? with
    | none => decide
    | some q => exact den q (List.mem_of_getElem? read)
  obtain ⟨first, second, _⟩ := columnActions_gadget selected untouched (List.getElem?_idxOf hj)
  have unique := columnActions_nodup selected untouched hs hu
  have h0 := idxOf_of_read unique first
  have h1 := idxOf_of_read unique second
  have same := Rational.le_iff_of_pos cutoffDen (Rational.addRaw_pos (d (3 * k)) (d (3 * k + 1)))
  rw [Rational.addRaw_toRat (d (3 * k)) (d (3 * k + 1))] at same
  unfold retainedColumnWeight blockMass
  rw [ite_eq_left (List.idxOf_lt_length_of_mem hj)]
  change (if cutoff.le (q0.addRaw q1) then q0 else Rational.zero).toRat =
    if cutoff.toRat ≤ (probabilityAt weights (cs.idxOf (.first j))).toRat +
      (probabilityAt weights (cs.idxOf (.second j))).toRat then (probabilityAt weights (cs.idxOf (.first j))).toRat else 0
  rw [h0, h1]
  by_cases keep : cutoff.toRat ≤ q0.toRat + q1.toRat
  · rw [ite_eq_left (same.mpr keep), ite_eq_left keep]
  · have drop : ¬ (cutoff.le (q0.addRaw q1)) := fun h => keep (same.mp h)
    rw [ite_eq_right drop, ite_eq_right keep, Rational.toRat_zero]

private theorem retained_untouched_toRat (selected untouched : List Nat)
    (hs : selected.Nodup) (hu : untouched.Nodup)
    (weights : List Rational) (cutoff : Rational) {j : Nat} (hj : j ∈ untouched) (absent : j ∉ selected) :
    let cs := columnActions selected untouched
    (retainedColumnWeight cutoff selected untouched weights j).toRat =
      (probabilityAt weights (cs.idxOf (.original j))).toRat := by
  dsimp only
  have h := columnActions_original selected untouched (List.getElem?_idxOf hj)
  unfold retainedColumnWeight
  rw [ite_eq_right (fun hk => absent (List.idxOf_lt_length_iff.mp hk)),
    idxOf_of_read (columnActions_nodup selected untouched hs hu) h]

/-- The retained column weight in the label-indexed simulated profile. -/
def columnWeight (selected : List Nat) (ε : Rat) (y : ColumnAction → Rat) (j : Nat) : Rat :=
  if j ∈ selected then
    if 11 * ε ≤ blockMass y j then y (.first j) else 0
  else y (.original j)

theorem retainedColumnWeight_toRat (level : Level) (n : Nat) (active : PayoffMatrix)
    (weights : List Rational) (den : ∀ q ∈ weights, 0 < q.denominator)
    (cutoff : Rational) (cutoffDen : 0 < cutoff.denominator) {ε : Rat}
    (cutoffEq : cutoff.toRat = 11 * ε) {j : Nat} (hj : j < n) :
    let parts := (List.range n).partition (selectedColumn level active)
    let y := fun c => (probabilityAt weights ((columnActions parts.1 parts.2).idxOf c)).toRat
    (retainedColumnWeight cutoff parts.1 parts.2 weights j).toRat = columnWeight parts.1 ε y j := by
  let parts := (List.range n).partition (selectedColumn level active)
  have hs : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have hu : parts.2.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  change _ = columnWeight parts.1 ε _ j
  by_cases member : j ∈ parts.1
  · rw [retained_select_toRat parts.1 parts.2 hs hu weights den cutoff cutoffDen member, cutoffEq]
    simp only [columnWeight, ite_eq_left member]; rfl
  · have untouched : j ∈ parts.2 := partition_untouched.mpr
      ⟨hj, Bool.eq_false_iff.mpr fun h => member (partition_selected.mpr ⟨hj, h⟩)⟩
    rw [retained_untouched_toRat parts.1 parts.2 hs hu weights cutoff untouched member]
    simp only [columnWeight, ite_eq_right member]; rfl

private theorem sum_zero_mask {α : Type} (xs : List α) (keep : α → Bool) (f : α → Rat) :
    (xs.map (fun a => if keep a then f a else 0)).sum = ((xs.filter keep).map f).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases h : keep a <;> simp [h, ih]

theorem retainedColumnWeights_sum (level : Level) (n : Nat) (active : PayoffMatrix)
    (weights : List Rational) (den : ∀ q ∈ weights, 0 < q.denominator)
    (cutoff : Rational) (cutoffDen : 0 < cutoff.denominator) {ε : Rat}
    (cutoffEq : cutoff.toRat = 11 * ε) :
    let parts := (List.range n).partition (selectedColumn level active)
    let cs := columnActions parts.1 parts.2
    ((List.range n).map fun j => (retainedColumnWeight cutoff parts.1 parts.2 weights j).toRat).sum =
      retainedColumnMass parts.1 parts.2 ε (fun c => (probabilityAt weights (cs.idxOf c)).toRat) := by
  dsimp only
  let parts := (List.range n).partition (selectedColumn level active)
  let y := fun c => (probabilityAt weights ((columnActions parts.1 parts.2).idxOf c)).toRat
  let f := fun j => (retainedColumnWeight cutoff parts.1 parts.2 weights j).toRat
  have hs : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have hu : parts.2.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have perm := (partition_perm (List.range n) (selectedColumn level active)).map f
  change ((List.range n).map f).sum = retainedColumnMass parts.1 parts.2 ε y
  rw [← perm.sum_eq, List.map_append, List.sum_append, retainedColumnMass, ← sum_zero_mask]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    dsimp only [f]
    rw [retained_select_toRat parts.1 parts.2 hs hu weights den cutoff cutoffDen hj, cutoffEq]
    simp only [decide_eq_true_eq]
    rfl
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have no : j ∉ parts.1 := fun h => Bool.noConfusion
      ((partition_selected.mp h).2.symm.trans (partition_untouched.mp hj).2)
    exact retained_untouched_toRat parts.1 parts.2 hs hu weights cutoff hj no

theorem recoveryCutoff_spec (ε : Rational) (positive : 0 < ε.denominator) :
    0 < (ε.mulRaw ⟨11, 1⟩).denominator ∧ (ε.mulRaw ⟨11, 1⟩).toRat = 11 * ε.toRat := by
  refine ⟨Rational.mulRaw_pos positive (by decide), ?_⟩
  rw [Rational.mulRaw_toRat]
  have eleven : (⟨11, 1⟩ : Rational).toRat = 11 := by norm_num [Rational.toRat_eq_div]
  rw [eleven, mul_comm]

/-- Each of the two vectors read by the recovery algorithm has positive
mass on an accepted profile of the simulated game. -/
theorem executable_recovery_masses {level : Level} {rows columns : List Unit} {a b : PayoffMatrix}
    (source : SourcePayoffs level columns.length a b) (size : rows.length = columns.length)
    (npos : 0 < columns.length) (validA : a.valid rows.length columns.length = true)
    (validB : b.valid columns.length rows.length = true)
    (ε : Rational) (εDen : 0 < ε.denominator) (nonnegative : 0 ≤ ε.toRat)
    (small : ε.toRat ≤ 1 / (528 * (columns.length : Rat)^2))
    (p : Profile) (accepted : checkSupportedProfile ε (simulate level rows columns a b) p = true) :
    let parts := (List.range columns.length).partition (selectedColumn level a)
    0 < ((List.range rows.length).map (fun i => (p.prob 0 (2 * parts.1.length + i)).toRat)).sum ∧
      0 < ((List.range columns.length).map fun j =>
        (retainedColumnWeight (ε.mulRaw ⟨11, 1⟩) parts.1 parts.2 (p.row 1) j).toRat).sum := by
  dsimp only
  have valid := simulate_valid level rows columns a b (size.symm ▸ npos) npos validA validB
  obtain ⟨mixed, supported⟩ := (checkSupportedProfile_iff ε _ _ valid εDen).mp accepted
  have eq := simulate_equilibrium level rows columns a b ε.toRat p.toRat
    (checkMixedProfile_sound _ _ mixed) supported
  have ⟨row, col⟩ := recovery_mass_bounds source npos rows size eq nonnegative small
  let parts := (List.range columns.length).partition (selectedColumn level a)
  have hs : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have nRat : (0 : Rat) < columns.length := by exact_mod_cast npos
  have den (q : Rational) (hq : q ∈ p.row 1) : 0 < q.denominator :=
    ((Rational.valid_iff q).mp ((Rational.probability_iff _).mp
      (checkMixedProfile_probabilities _ _ mixed 1 q hq)).1).1
  obtain ⟨cutoffDen, cutoffEq⟩ := recoveryCutoff_spec ε εDen
  constructor
  · change 0 < ((List.range rows.length).map (fun i => p.toRat 0 (2 * parts.1.length + i))).sum
    rw [originalRowWeights_sum parts.1 rows hs p]
    exact (div_pos (by norm_num) (mul_pos (by norm_num) nRat)).trans_le row
  · rw [retainedColumnWeights_sum level _ a _ den _ cutoffDen cutoffEq]
    exact (div_pos (by norm_num) (mul_pos (by norm_num) nRat)).trans_le col

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
