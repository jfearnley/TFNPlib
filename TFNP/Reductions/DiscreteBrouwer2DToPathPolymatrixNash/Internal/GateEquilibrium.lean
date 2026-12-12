import Mathlib.Tactic

/-! # Equilibrium equations for the caterpillar game gadgets -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal

/-- The two complementary actions of each player have total mass `mass`.
For the variable player, their payoffs from the gate are `mass - test`
and `test`. For the constraint player they are `value` and `input`.
A term common to the two actions cancels in each best-response inequality. -/
theorem gate_clamp {mass value test input : Rat}
    (valueLower : 0 ≤ value) (valueUpper : value ≤ mass)
    (testLower : 0 ≤ test) (testUpper : test ≤ mass)
    (variableFirst : 0 < value → test ≤ mass - test)
    (variableSecond : 0 < mass - value → mass - test ≤ test)
    (constraintFirst : 0 < test → input ≤ value)
    (constraintSecond : 0 < mass - test → value ≤ input) :
    value = min (max input 0) mass := by
  apply le_antisymm
  · refine le_min ?_ valueUpper
    by_contra! h
    have valuePos : 0 < value := lt_of_le_of_lt (le_max_right input 0) h
    have tooHigh : input < value := lt_of_le_of_lt (le_max_left input 0) h
    have zero : mass - test = 0 := by
      by_contra ne
      have positive := lt_of_le_of_ne (sub_nonneg.mpr testUpper) (Ne.symm ne)
      exact (not_le_of_gt tooHigh) (constraintSecond positive)
    have response := variableFirst valuePos
    linarith
  · by_contra! h
    obtain ⟨ltInput, ltMass⟩ := lt_min_iff.mp h
    have inputAbove : value < input := by
      rcases max_cases input 0 with ⟨h, _⟩ | ⟨h, _⟩
      · simpa only [h] using ltInput
      · rw [h] at ltInput
        exact (not_lt_of_ge valueLower ltInput).elim
    have zero : test = 0 := by
      by_contra ne
      exact (not_le_of_gt inputAbove) (constraintFirst (lt_of_le_of_ne testLower (Ne.symm ne)))
    have response := variableSecond (sub_pos.mpr ltMass)
    linarith

open scoped BigOperators

/-- In the high-stakes zero-sum interaction, each of the ten pairs has
mass `1/10` on the spine player. The mixer can put mass only on pairs
that maximize the spine player's mass. An ordinary payoff difference
on the spine is at most `4 * bound` across both neighboring games. -/
theorem pairMass_eq {spine mixer : Fin 10 → Rat} {stake bound : Rat}
    (spineSum : ∑ i, spine i = 1) (mixerSum : ∑ i, mixer i = 1)
    (stakePos : 0 < stake) (stakeLarge : 40 * bound < stake)
    (mixerBest : ∀ i j, 0 < mixer i → spine j ≤ spine i)
    (spineBest : ∀ i j, 0 < spine i → stake * (mixer i - mixer j) ≤ 4 * bound)
    (i : Fin 10) : spine i = 1 / 10 := by
  have someMixer : ∃ a, 1 / 10 ≤ mixer a := by
    by_contra! small
    have sum := Finset.sum_lt_sum_of_nonempty (s := Finset.univ)
      (f := mixer) (g := fun _ => (1 / 10 : Rat)) Finset.univ_nonempty (fun a _ => small a)
    simp [mixerSum] at sum
  obtain ⟨a, ha⟩ := someMixer
  have maxSpine : ∀ b, spine b ≤ spine a := fun b => mixerBest a b (by linarith)
  have minAve : 1 / 10 ≤ spine a := by
    have sum := Finset.sum_le_sum (s := Finset.univ)
      (f := spine) (g := fun _ => spine a) (fun b _ => maxSpine b)
    simp only [spineSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at sum
    linarith
  have maxAll (b : Fin 10) : spine b = spine a := by
    apply le_antisymm (maxSpine b)
    by_contra! strictlyLess
    have zero : mixer b ≤ 0 := by
      by_contra! positive
      exact (not_le_of_gt strictlyLess) (mixerBest b a positive)
    have diff : 1 / 10 ≤ mixer a - mixer b := by linarith
    have price := mul_le_mul_of_nonneg_left diff stakePos.le
    have deviation := spineBest a b (by linarith)
    linarith
  have sum : (∑ b : Fin 10, spine b) = 10 * spine a := by
    simp [maxAll, nsmul_eq_mul]
  rw [spineSum] at sum
  rw [maxAll i]
  linarith

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal
