import TFNP.Reductions.RePolymatrixToReBimatrix.Construction

/-!
# Probability estimates for the Section 5 construction

Appendix B.2 propagates a low-mass index around the two cyclic shifts.
Appendix B.4 uses the lower mass bound and near-uniformity of the primary
pairs to turn a supported-action payoff comparison into a comparison
in the original polymatrix game.
-/

namespace TFNP.RePolymatrixToReBimatrix

open scoped BigOperators

/-- The mass bound 1/(2KN) of Lemma 2, for K = 8. -/
def lowerMass (n : Nat) : Rat := 1 / (16 * (indexCount n : Rat))

theorem lowerMass_pos (n : Nat) : 0 < lowerMass n := by
  have count : 0 < indexCount n := by unfold indexCount; omega
  unfold lowerMass
  exact div_pos (by norm_num) (mul_pos (by norm_num) (by exact_mod_cast count))

private theorem card_mul_lowerMass (n : Nat) : (indexCount n : Rat) * lowerMass n = 1 / 16 := by
  have positive : (0 : Rat) < (indexCount n : Rat) := by unfold indexCount; positivity
  unfold lowerMass
  field_simp [positive.ne']

/-- If a low mass forces a low mass at its cyclic partner in each
direction, then neither player can give any index a low mass. -/
theorem index_mass_bound (n : Nat) (x y : Nat → Rat)
    (total : (∑ i ∈ Finset.range (indexCount n), x i) = 1)
    (forward : ∀ i < indexCount n, x i < lowerMass n → y (shiftIndex n (n + 2) i) < lowerMass n)
    (backward : ∀ j < indexCount n, y j < lowerMass n → x (shiftIndex n (n + 1) j) < lowerMass n) :
    (∀ i < indexCount n, lowerMass n ≤ x i) ∧ ∀ j < indexCount n, lowerMass n ≤ y j := by
  have rowBound (i : Nat) (inside : i < indexCount n) : lowerMass n ≤ x i := by
    by_contra! low
    have advance (i : Nat) (hi : i < indexCount n) (small : x i < lowerMass n) :
        x (shiftIndex n 1 i) < lowerMass n := by
      rw [← next_index n i]
      exact backward _ (shiftIndex_in_range ..) (forward i hi small)
    have iterate (k : Nat) : x ((i + k) % indexCount n) < lowerMass n := by
      induction k with
      | zero => simpa only [Nat.add_zero, Nat.mod_eq_of_lt inside] using low
      | succ k ih =>
        have bound := Nat.mod_lt (i + k) (show 0 < indexCount n by unfold indexCount; omega)
        have next := advance _ bound ih
        unfold shiftIndex at next
        rwa [Nat.mod_add_mod, Nat.add_assoc] at next
    have all (j : Nat) (hj : j < indexCount n) : x j ≤ lowerMass n := by
      have h := iterate (indexCount n - i + j)
      have offset : i + (indexCount n - i + j) = j + indexCount n := by omega
      rw [offset, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at h
      exact h.le
    have aggregate : (∑ j ∈ Finset.range (indexCount n), x j) ≤
        ∑ _j ∈ Finset.range (indexCount n), lowerMass n :=
      Finset.sum_le_sum fun j hj => all j (Finset.mem_range.mp hj)
    rw [total] at aggregate
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, card_mul_lowerMass] at aggregate
    norm_num at aggregate
  refine ⟨rowBound, fun j inside => ?_⟩
  by_contra! low
  exact not_lt_of_ge (rowBound _ (shiftIndex_in_range ..)) (backward j inside low)

/-- The payoff estimates for a primary index in Appendix B.2 exclude
its actions whenever the predecessor mass is too small. Either the
secondary action at the heaviest contributing index beats it, or the
uniform lower bound on the best payoff suffices. -/
theorem primary_exclusion {n : Nat} {ε mass primary witness best : Rat}
    (small : ε < lowerMass n / 3) (primaryCap : primary ≤ 4 * mass + lowerMass n)
    (secondaryFloor : 8 * mass ≤ witness) (bestFloor : 16 * lowerMass n ≤ best) :
    ε < witness - primary ∨ ε < best - primary := by
  have positive := lowerMass_pos n
  by_cases gap : ε < 4 * mass - lowerMass n
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith [le_of_not_gt gap])

private theorem distributed_gain (indices : List Nat) (gain mass : Nat → Rat) (reference : Rat) :
    (indices.map (fun j => mass j * gain j)).sum =
      reference * (indices.map gain).sum + (indices.map (fun j => (mass j - reference) * gain j)).sum := by
  induction indices with
  | nil => simp
  | cons j rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    ring

/-- A supported-branch comparison in the bimatrix game bounds the
corresponding unweighted payoff gap in the polymatrix game. The list
contains the at most two nonzero incoming interactions. -/
theorem recovered_gain_le (n : Nat) (indices : List Nat) (gain mass : Nat → Rat)
    (reference ε : Rat) (nonnegative : 0 ≤ ε) (count : indices.length ≤ 2)
    (refBound : lowerMass n ≤ reference)
    (close : ∀ j ∈ indices, |mass j - reference| ≤ ε / 8)
    (bounded : ∀ j ∈ indices, |gain j| ≤ 2)
    (weighted : (indices.map (fun j => mass j * gain j)).sum ≤ ε) :
    (indices.map gain).sum ≤ 24 * (indexCount n : Rat) * ε := by
  have term (j : Nat) (hj : j ∈ indices) : -(ε / 4) ≤ (mass j - reference) * gain j := by
    have product : |(mass j - reference) * gain j| ≤ ε / 8 * 2 := by
      rw [abs_mul]
      exact mul_le_mul (close j hj) (bounded j hj) (abs_nonneg _)
        (div_nonneg nonnegative (by norm_num))
    have := (abs_le.mp product).1
    linarith
  have sumError : -(ε / 2) ≤ (indices.map (fun j => (mass j - reference) * gain j)).sum := by
    cases indices with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      linarith
    | cons i others =>
      have first := term i (by simp)
      cases others with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith
      | cons j rest =>
        have second := term j (by simp)
        have empty : rest = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at count
          omega
        subst rest
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        linarith
  rw [distributed_gain indices gain mass reference] at weighted
  let gap := (indices.map gain).sum
  by_cases positive : 0 ≤ gap
  · apply le_of_mul_le_mul_left _ (lowerMass_pos n)
    have scaled : lowerMass n * (24 * (indexCount n : Rat) * ε) = 3 / 2 * ε := by
      calc
        _ = 24 * ((indexCount n : Rat) * lowerMass n) * ε := by ring
        _ = _ := by rw [card_mul_lowerMass]; ring
    rw [scaled]
    have bound := mul_le_mul_of_nonneg_right refBound positive
    dsimp only [gap] at bound
    linarith
  · exact (le_of_not_ge positive).trans
      (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) nonnegative)

end TFNP.RePolymatrixToReBimatrix
