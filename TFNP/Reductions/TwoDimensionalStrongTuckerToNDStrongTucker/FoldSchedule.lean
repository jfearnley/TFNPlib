import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.SymmetricAxes

/-! # Scheduling enough symmetric folds to fit each axis into eight positions -/

namespace TFNP.PlanarPath

open LinearSystem (magnitudeWidth magnitudeWidth_spec)

def symmetricFoldedLast (last : Nat) : Nat :=
  if last ≤ 7 then last else symmetricFoldChunk last + 2

def symmetricFoldTick (acc : Nat × List FoldStep) : Nat × List FoldStep :=
  if acc.1 ≤ 7 then acc
  else (symmetricFoldedLast acc.1, ⟨acc.1, symmetricFoldChunk acc.1⟩ :: acc.2)

def symmetricAxisSchedule (last : Nat) : Nat × List FoldStep :=
  let fuel := magnitudeWidth last
  (fuel ++ fuel).foldl (fun acc _ => symmetricFoldTick acc) (evenWidthLast last, [])

/-- The schedule stores the last fold first, in the order used to decode a point. -/
inductive SymmetricFoldChain (initial : Nat) : Nat → List FoldStep → Prop where
  | initial : SymmetricFoldChain initial initial []
  | next {last : Nat} {steps : List FoldStep} (large : 7 < last) (odd : last % 2 = 1)
      (previous : SymmetricFoldChain initial last steps) :
      SymmetricFoldChain initial (symmetricFoldedLast last) (⟨last, symmetricFoldChunk last⟩ :: steps)

private theorem symmetricFoldTick_width (acc : Nat × List FoldStep) :
    (symmetricFoldTick acc).1 = symmetricFoldedLast acc.1 := by
  by_cases small : acc.1 ≤ 7 <;> simp [symmetricFoldTick, symmetricFoldedLast, small]

private theorem symmetricFoldedLast_odd {last : Nat} (odd : last % 2 = 1) :
    symmetricFoldedLast last % 2 = 1 := by
  unfold symmetricFoldedLast
  split
  · exact odd
  · exact symmetricFoldBound_odd odd

private theorem symmetricFoldedLast_le {last : Nat} (odd : last % 2 = 1) : symmetricFoldedLast last ≤ last := by
  unfold symmetricFoldedLast
  split
  · exact le_rfl
  · exact (symmetricFoldBound_decreases (by omega) odd).le

private theorem symmetricFoldedLast_shrinks {last : Nat} (large : 7 < last) (odd : last % 2 = 1) :
    3 * symmetricFoldedLast last ≤ 2 * last := by
  rw [symmetricFoldedLast, ite_eq_right (by omega)]
  have exactSize := symmetricFoldChunk_exact last
  have margin : symmetricFoldMargin last < 3 := Nat.mod_lt _ (by decide)
  by_cases small : last < 11
  · have nine : last = 9 := by omega
    subst last
    decide
  · omega

private theorem twoSymmetricFolds_bound {last : Nat} (odd : last % 2 = 1) :
    symmetricFoldedLast (symmetricFoldedLast last) ≤ max 7 (last / 2) := by
  by_cases small : symmetricFoldedLast (symmetricFoldedLast last) ≤ 7
  · exact small.trans (le_max_left ..)
  · have middleOdd := symmetricFoldedLast_odd odd
    have middle : 7 < symmetricFoldedLast last :=
      (Nat.lt_of_not_ge small).trans_le (symmetricFoldedLast_le middleOdd)
    have first := symmetricFoldedLast_shrinks (middle.trans_le (symmetricFoldedLast_le odd)) odd
    have second := symmetricFoldedLast_shrinks middle middleOdd
    exact (show symmetricFoldedLast (symmetricFoldedLast last) ≤ last / 2 by omega).trans (le_max_right ..)

private theorem symmetricFolds_small (d n : Nat) (odd : n % 2 = 1) (fits : n < 2 ^ d) :
    (symmetricFoldedLast^[d + d]) n ≤ 7 := by
  induction d generalizing n with
  | zero => simpa using (show n ≤ 7 by simp at fits; omega)
  | succ d ih =>
    rw [show d + 1 + (d + 1) = d + d + 2 by omega, Function.iterate_add_apply]
    let next := symmetricFoldedLast (symmetricFoldedLast n)
    have nextOdd : next % 2 = 1 := symmetricFoldedLast_odd (symmetricFoldedLast_odd odd)
    have bound : next ≤ max 7 (n / 2) := twoSymmetricFolds_bound odd
    change (symmetricFoldedLast^[d + d]) next ≤ 7
    by_cases small : next ≤ 7
    · have fixes (j : Nat) : (symmetricFoldedLast^[j]) next = next := by
        induction j with
        | zero => rfl
        | succ j rec => rw [Function.iterate_succ_apply', rec, symmetricFoldedLast, ite_eq_left small]
      rwa [fixes]
    · apply ih next nextOdd
      rw [Nat.pow_succ] at fits
      omega

theorem symmetricAxisSchedule_small (last : Nat) : (symmetricAxisSchedule last).1 ≤ 7 := by
  by_cases zero : last = 0
  · subst last
    simp [symmetricAxisSchedule, magnitudeWidth, evenWidthLast]
  have rounds (initial : Nat × List FoldStep) (fuel : List Unit) :
      (fuel.foldl (fun acc _ => symmetricFoldTick acc) initial).1 =
        (symmetricFoldedLast^[fuel.length]) initial.1 := by
    induction fuel generalizing initial with
    | nil => rfl
    | cons _ tail ih =>
      rw [List.foldl_cons, ih, symmetricFoldTick_width, List.length_cons, Function.iterate_succ_apply]
  unfold symmetricAxisSchedule
  rw [rounds, List.length_append]
  apply symmetricFolds_small _ _ (evenWidthLast_odd last)
  have bound := magnitudeWidth_spec last
  by_cases even : last % 2 = 0
  · cases width : (magnitudeWidth last).length with
    | zero =>
      simp [width] at bound
      omega
    | succ d =>
      simp only [evenWidthLast, even, ↓reduceIte, width, Nat.pow_succ] at bound ⊢
      omega
  · simpa [evenWidthLast, even] using bound

theorem symmetricAxisSchedule_chain (last : Nat) :
    SymmetricFoldChain (evenWidthLast last) (symmetricAxisSchedule last).1 (symmetricAxisSchedule last).2 ∧
      (symmetricAxisSchedule last).1 % 2 = 1 := by
  have chain (initial : Nat × List FoldStep) (fuel : List Unit)
      (valid : SymmetricFoldChain (evenWidthLast last) initial.1 initial.2) (odd : initial.1 % 2 = 1) :
      let scheduled := fuel.foldl (fun acc _ => symmetricFoldTick acc) initial
      SymmetricFoldChain (evenWidthLast last) scheduled.1 scheduled.2 ∧ scheduled.1 % 2 = 1 := by
    induction fuel generalizing initial with
    | nil => exact ⟨valid, odd⟩
    | cons _ tail ih =>
      simp only [List.foldl_cons]
      apply ih
      · by_cases small : initial.1 ≤ 7
        · simpa [symmetricFoldTick, small] using valid
        · simpa [symmetricFoldTick, small] using SymmetricFoldChain.next (by omega) odd valid
      · rw [symmetricFoldTick_width]
        exact symmetricFoldedLast_odd odd
  exact chain (evenWidthLast last, []) _ .initial (evenWidthLast_odd last)

end TFNP.PlanarPath
