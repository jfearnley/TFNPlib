import TFNP.Reductions.StrongSpernerToPureCircuit.Sorting
import TFNP.Reductions.StrongSpernerToPureCircuit.Purification
import TFNP.Problems.StrongSperner

/-!
# Spaced selection after weak sorting

The checked sorting circuit forces its zero prefix and one suffix.
Selecting indices farther apart than the number of indeterminate inputs
leaves at most one indeterminate selection. When every selected index is
in a forced prefix or suffix, the selected row has that pure sign.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Lemma 3.5 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuit

local instance : LawfulBEq Value where
  eq_of_beq := by intro a b; cases a <;> cases b <;> decide
  rfl := by intro a; cases a <;> decide

private def bands (xs : List Value) : List Value :=
  List.replicate (xs.count .zero) .zero ++
    (List.replicate (xs.count .indeterminate) .indeterminate ++ List.replicate (xs.count .one) .one)

private theorem bands_perm (xs : List Value) : (bands xs).Perm xs := by
  apply List.perm_iff_count.mpr
  intro a
  cases a <;> simp [bands, List.count_append, List.count_replicate]

private theorem bands_ordered (xs : List Value) : (bands xs).Pairwise (fun a b => a.rank ≤ b.rank) := by
  simp only [bands, List.pairwise_append]
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl 0))
  · exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl 1))
  · exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl 2))
  · intro a ha b hb
    obtain rfl := (List.mem_replicate.mp ha).2
    obtain rfl := (List.mem_replicate.mp hb).2
    decide
  · intro a ha b _
    obtain rfl := (List.mem_replicate.mp ha).2
    exact Nat.zero_le b.rank

private theorem sortIdeal_eq_bands (xs : List Value) : sortIdeal xs = bands xs := by
  refine List.Perm.eq_of_pairwise ?_ (sortIdeal_ordered xs) (bands_ordered xs)
    ((sortIdeal_perm xs).trans (bands_perm xs).symm)
  intro a b _ _ ab ba
  cases a <;> cases b <;> simp_all [Value.rank]

private theorem band_count (xs : List Value) :
    xs.count .zero + xs.count .indeterminate + xs.count .one = xs.length := by
  have h := (bands_perm xs).length_eq
  simpa only [bands, List.length_append, List.length_replicate, Nat.add_assoc] using h

private theorem refine_at {xs ys : List Value} (h : SortCheck xs ys) {i : Nat} (valid : i < xs.length) :
    Refines (Gate.read (bands xs) i) (Gate.read ys i) := by
  have sorted := h.refines
  rw [sortIdeal_eq_bands] at sorted
  have iw : i < (bands xs).length := (bands_perm xs).length_eq.symm ▸ valid
  have yw : i < ys.length := sorted.length_eq ▸ iw
  simp only [Gate.read, List.getElem?_eq_getElem iw, List.getElem?_eq_getElem yw, Option.getD_some]
  exact sorted.get iw yw

theorem SortCheck.zero_at {xs ys : List Value} (h : SortCheck xs ys) {i : Nat}
    (left : i < xs.count .zero) : Gate.read ys i = .zero := by
  have within := left.trans_le List.count_le_length
  have relation := refine_at h within
  have low : Gate.read (bands xs) i = .zero := by
    unfold Gate.read bands
    rw [List.getElem?_append_left (by simpa using left)]
    simp [left]
  rw [low] at relation
  exact (relation.resolve_left (by decide)).symm

theorem SortCheck.one_at {xs ys : List Value} (h : SortCheck xs ys) {i : Nat}
    (right : xs.length - xs.count .one ≤ i) (within : i < xs.length) : Gate.read ys i = .one := by
  have count := band_count xs
  have first : xs.count .zero ≤ i := by omega
  have second : xs.count .indeterminate ≤ i - xs.count .zero := by omega
  have last : i - xs.count .zero - xs.count .indeterminate < xs.count .one := by omega
  have high : Gate.read (bands xs) i = .one := by
    unfold Gate.read bands
    rw [List.getElem?_append_right (by simpa using first)]
    simp only [List.length_replicate]
    rw [List.getElem?_append_right (by simpa using second)]
    simp [last]
  have relation := refine_at h within
  rw [high] at relation
  exact (relation.resolve_left (by decide)).symm

theorem SortCheck.indeterminate_band {xs ys : List Value} (h : SortCheck xs ys) {i : Nat}
    (within : i < xs.length) (unknown : Gate.read ys i = .indeterminate) :
    xs.count .zero ≤ i ∧ i < xs.count .zero + xs.count .indeterminate := by
  constructor
  · by_contra! before
    have zero := h.zero_at before
    rw [unknown] at zero
    contradiction
  · by_contra! after
    have right : xs.length - xs.count .one ≤ i := by have := band_count xs; omega
    have one := h.one_at right within
    rw [unknown] at one
    contradiction

/-- The selected values, starting at the zero-based offset `start`. -/
def selectSorted (values : List Value) (start amount gap : Nat) : List Value :=
  (List.range' start amount gap).map (Gate.read values)

private theorem selected_gap {start amount gap a b : Nat}
    (ha : a ∈ List.range' start amount gap) (hb : b ∈ List.range' start amount gap)
    (before : a < b) : a + gap ≤ b := by
  obtain ⟨i, _, atI⟩ := List.mem_range'.mp ha
  obtain ⟨j, _, atJ⟩ := List.mem_range'.mp hb
  have ij : i < j := by
    by_contra! ge
    have le := Nat.mul_le_mul_left gap ge
    omega
  have distance := Nat.mul_le_mul_left gap (Nat.succ_le_of_lt ij)
  rw [Nat.mul_succ] at distance
  omega

theorem SortCheck.selected_indeterminate_le_one {xs ys : List Value} (h : SortCheck xs ys)
    {start amount gap : Nat} (gapBound : xs.count .indeterminate < gap)
    (fits : ∀ i ∈ List.range' start amount gap, i < xs.length) :
    (selectSorted ys start amount gap).count .indeterminate ≤ 1 := by
  let ports := List.range' start amount gap
  let isUnknown := fun i => Gate.read ys i == Value.indeterminate
  have count : (selectSorted ys start amount gap).count .indeterminate =
      (ports.filter isUnknown).length := by
    simp only [selectSorted, List.count_eq_length_filter, List.filter_map, List.length_map,
      Function.comp_def, ports, isUnknown]
  rw [count]
  have ordered : (ports.filter isUnknown).Pairwise (· < ·) :=
    (List.pairwise_lt_range' gap (by omega)).filter _
  generalize filterEq : ports.filter isUnknown = impure at ordered ⊢
  cases impure with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest =>
      have ab : a < b := (List.pairwise_cons.mp ordered).1 b (List.mem_cons_self ..)
      have aIn : a ∈ ports.filter isUnknown := by rw [filterEq]; simp
      have bIn : b ∈ ports.filter isUnknown := by rw [filterEq]; simp
      obtain ⟨aPort, aValue⟩ := List.mem_filter.mp aIn
      obtain ⟨bPort, bValue⟩ := List.mem_filter.mp bIn
      have aBand := h.indeterminate_band (fits a aPort) (beq_iff_eq.mp aValue)
      have bBand := h.indeterminate_band (fits b bPort) (beq_iff_eq.mp bValue)
      have apart := selected_gap aPort bPort ab
      omega

theorem SortCheck.selected_all_zero {xs ys : List Value} (h : SortCheck xs ys)
    {start amount gap : Nat} (fits : ∀ i ∈ List.range' start amount gap, i < xs.count .zero) :
    ∀ v ∈ selectSorted ys start amount gap, v = .zero := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact h.zero_at (fits i hi)

theorem SortCheck.selected_all_one {xs ys : List Value} (h : SortCheck xs ys)
    {start amount gap : Nat} (fits : ∀ i ∈ List.range' start amount gap,
      xs.length - xs.count .one ≤ i ∧ i < xs.length) :
    ∀ v ∈ selectSorted ys start amount gap, v = .one := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  exact h.one_at (fits i hi).1 (fits i hi).2

end TFNP.PureCircuit

namespace TFNP.StrongSperner

open PureCircuit.PurificationTree

/-- Decode a column by using the number of ones as each unary coordinate. -/
def columnPoint (axes : List (List PureCircuit.PurificationTree)) (column : Nat) : Point :=
  axes.map fun axis => List.replicate (columnOnes axis column) ()

theorem columnPoint_valid (x : Instance) (axes : List (List PureCircuit.PurificationTree))
    (dimension : axes.length = x.axes.length) (width : ∀ axis ∈ axes, axis.length < x.side.length)
    (column : Nat) : x.validPoint (columnPoint axes column) = true := by
  simp only [Instance.validPoint, columnPoint, List.length_map, dimension, beq_self_eq_true,
    Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  intro c hc
  obtain ⟨axis, ha, rfl⟩ := List.mem_map.mp hc
  rw [List.length_replicate]
  exact (List.countP_le_length).trans_lt (width axis ha)

theorem columnPoint_close (axes : List (List PureCircuit.PurificationTree)) {i j : Nat}
    (width : ∀ axis ∈ axes, ∀ t ∈ axis, i < t.leaves.length ∧ j < t.leaves.length)
    (checked : ∀ axis ∈ axes, ∀ t ∈ axis, t.checked = true)
    (rootBound : ∀ axis ∈ axes, axis.countP (fun t => t.value == .indeterminate) ≤ 1) :
    close (columnPoint axes i) (columnPoint axes j) = true := by
  induction axes with
  | nil => rfl
  | cons axis axes ih =>
    change close (List.replicate (columnOnes axis i) () :: columnPoint axes i)
      (List.replicate (columnOnes axis j) () :: columnPoint axes j) = true
    simp only [close, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.length_replicate,
      decide_eq_true_eq]
    have head := List.mem_cons_self (a := axis) (l := axes)
    have ⟨first, second⟩ := columnOnes_close axis (width axis head) (checked axis head)
    have maxRoot := rootBound axis head
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact ih (fun a ha => width a (List.mem_cons_of_mem _ ha))
      (fun a ha => checked a (List.mem_cons_of_mem _ ha)) (fun a ha => rootBound a (List.mem_cons_of_mem _ ha))

end TFNP.StrongSperner
