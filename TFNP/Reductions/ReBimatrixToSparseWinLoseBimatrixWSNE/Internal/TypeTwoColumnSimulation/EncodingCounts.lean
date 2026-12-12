import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.Layout
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.InputConditions

/-! # Counts for the three copies of a selected type-two column -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open BimatrixStageOne (two ZeroOrOne)
open ReBimatrix (nonzeroCount SmallPayoff)

private theorem count_at_indices {α : Type} (xs : List α) (p : α → Bool) :
    ((List.range xs.length).countP fun i => (xs[i]?).any p) = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
      simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.any_some, ih, List.countP_cons]

private theorem count_initial_matches {α : Type} (xs : List α) (p : α → Bool) (k : Nat) :
    ((List.range xs.length).countP fun i => (xs[i]?).any p && decide ((xs.take i).countP p < k)) =
      min k (xs.countP p) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
      simp only [Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.any_some,
        List.take_zero, List.take_succ_cons, List.countP_cons, List.countP_nil]
      by_cases hx : p x = true
      · cases k with
        | zero => simp [hx]
        | succ k =>
            simp only [hx, Bool.true_and, ite_true, Nat.zero_lt_succ, decide_true]
            rw [show (fun i => (xs[i]?).any p && decide (((xs.take i).countP p) + 1 < k + 1)) =
              (fun i => (xs[i]?).any p && decide ((xs.take i).countP p < k)) by funext i; simp]
            rw [ih]
            omega
      · have h0 := Bool.eq_false_iff.mpr hx
        simp [h0, ih]

private theorem count_first_and_later {α : Type} (xs : List α) (p : α → Bool) (k : Nat) :
    ((List.range xs.length).countP fun i => (xs[i]?).any p && decide ((xs.take i).countP p < k)) +
    ((List.range xs.length).countP fun i => (xs[i]?).any p && !decide ((xs.take i).countP p < k)) = xs.countP p := by
  let indices := List.range xs.length
  let inColumn := fun i : Nat => (xs[i]?).any p
  let rank := fun i : Nat => decide ((xs.take i).countP p < k)
  have first : (indices.filter inColumn).countP rank = indices.countP (fun i => inColumn i && rank i) := by
    simp [List.countP_filter, Bool.and_comm]
  have later : (indices.filter inColumn).countP (fun i => !rank i) = indices.countP (fun i => inColumn i && !rank i) := by
    simp [List.countP_filter, Bool.and_comm]
  change indices.countP (fun i => inColumn i && rank i) + indices.countP (fun i => inColumn i && !rank i) = _
  have len := TypeOneColumnSimulation.partition_length (indices.filter inColumn) rank
  simp only [List.partition_eq_filter_filter, ← List.countP_eq_length_filter, Function.comp_def] at len
  rw [← first, ← later, len]
  exact count_at_indices xs p

private theorem one_at_index (a : PayoffMatrix) (j i : Nat) :
    (a[i]?).any (fun row => row[j]?.getD Rational.zero == Rational.one) = (a.entry i j == Rational.one) := by
  cases h : a[i]? <;> simp [PayoffMatrix.entry, h, Rational.zero, Rational.one]

private theorem atMost_threeOnes_of_two {xs : List Rational} (shape : BimatrixStageTwo.ColumnShape xs)
    (present : two ∈ xs) : xs.countP (· == Rational.one) ≤ 3 := by
  have bound := shape.2.2
  have counts : xs.countP (· == Rational.one) + xs.countP (· == two) = nonzeroCount xs := by
    have allowed := shape.1
    clear shape present bound
    induction xs with
    | nil => rfl
    | cons q rest ih =>
        have values := allowed q (List.mem_cons_self ..)
        have tail := ih (fun v hv => allowed v (List.mem_cons_of_mem _ hv))
        rcases values with rfl | rfl | rfl <;>
          simp [nonzeroCount, two, Rational.one, Rational.zero] at tail ⊢ <;> omega
  have one : 0 < xs.countP (· == two) := List.countP_pos_iff.mpr ⟨two, present, by decide⟩
  omega

private theorem oneCount (a : PayoffMatrix) (j : Nat) :
    (a.countP fun r => r[j]?.getD Rational.zero == Rational.one) =
      ((List.range a.length).map fun i => a.entry i j).countP (· == Rational.one) := by
  rw [← count_at_indices]
  simp only [List.countP_map, Function.comp_def, one_at_index]

private theorem first_encoding_eq (a : PayoffMatrix) (i j : Nat) :
    ((encodingPart a i j .first).numerator != 0) =
      ((a.entry i j == Rational.one) && !hasTwoOnes (a.take i) j) := by
  unfold encodingPart
  by_cases t : a.entry i j = two
  · simp [t, two, Rational.zero, Rational.one]
  · by_cases o : a.entry i j = Rational.one
    · cases e : hasTwoOnes (a.take i) j <;> simp [o, two, Rational.zero, Rational.one]
    · simp [t, o, Rational.zero]

private theorem second_encoding_eq (a : PayoffMatrix) (i j : Nat) :
    ((encodingPart a i j .second).numerator != 0) =
      ((a.entry i j == two) || ((a.entry i j == Rational.one) && hasTwoOnes (a.take i) j)) := by
  unfold encodingPart
  by_cases t : a.entry i j = two
  · simp [t, Rational.one]
  · by_cases o : a.entry i j = Rational.one
    · cases e : hasTwoOnes (a.take i) j <;> simp [o, two, Rational.zero, Rational.one]
    · simp [t, o, Rational.zero]

private theorem third_encoding_eq (a : PayoffMatrix) (i j : Nat) :
    ((encodingPart a i j .third).numerator != 0) = (a.entry i j == two) := by
  unfold encodingPart
  by_cases t : a.entry i j = two
  · simp [t, Rational.one]
  · by_cases o : a.entry i j = Rational.one
    · cases e : hasTwoOnes (a.take i) j <;> simp [o, two, Rational.zero, Rational.one]
    · simp [t, o, Rational.zero]

private theorem countP_or_bound {α : Type} (xs : List α) (f g : α → Bool) :
    xs.countP (fun x => f x || g x) ≤ xs.countP f + xs.countP g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.countP_cons]
      by_cases fx : f x = true <;> by_cases gx : g x = true <;> simp [fx, gx] <;> omega

theorem encoding_nonzeroCount_le_two {a : PayoffMatrix} {rows j : Nat} (size : a.length = rows)
    (shape : BimatrixStageTwo.ColumnShape ((List.range rows).map fun i => a.entry i j))
    (selected : selectedColumn a j = true) (slot : Slot) :
    nonzeroCount ((List.range rows).map fun i => encodingPart a i j slot) ≤ 2 := by
  subst rows
  let p := fun r : List Rational => r[j]?.getD Rational.zero == Rational.one
  let count := a.countP p
  obtain ⟨i, hi, equal⟩ := (selectedColumn_iff a j).mp selected
  have total : count ≤ 3 := by
    rw [show count = a.countP p from rfl, oneCount]
    exact atMost_threeOnes_of_two shape (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, equal⟩)
  have rank (i : Nat) : (!hasTwoOnes (a.take i) j) = decide ((a.take i).countP p < 2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_true_eq]
    rw [← Bool.not_eq_true, hasTwoOnes_iff]
    exact not_le
  have early : ((List.range a.length).countP fun i =>
      (a.entry i j == Rational.one) && !hasTwoOnes (a.take i) j) = min 2 count := by
    rw [show (fun i => (a.entry i j == Rational.one) && !hasTwoOnes (a.take i) j) =
        (fun i => (a[i]?).any p && decide ((a.take i).countP p < 2)) by
      funext i
      rw [rank, ← one_at_index]]
    exact count_initial_matches a p 2
  have later : ((List.range a.length).countP fun i =>
      (a.entry i j == Rational.one) && hasTwoOnes (a.take i) j) ≤ 1 := by
    have sum := count_first_and_later a p 2
    simp only [← rank, Bool.not_not] at sum
    simp only [p, one_at_index] at sum
    change _ + _ = count at sum
    rw [early] at sum
    omega
  have twos : ((List.range a.length).countP fun i => a.entry i j == two) ≤ 1 := by
    simpa only [List.countP_map, Function.comp_def] using shape.2.1
  cases slot
  · simp only [nonzeroCount, List.countP_map, Function.comp_def, first_encoding_eq, early]
    omega
  · rw [nonzeroCount, List.countP_map]
    simp only [Function.comp_def, second_encoding_eq]
    exact (countP_or_bound _ _ _).trans (show _ ≤ 2 by omega)
  · simpa only [nonzeroCount, List.countP_map, Function.comp_def, third_encoding_eq] using twos.trans (by decide : 1 ≤ 2)

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
