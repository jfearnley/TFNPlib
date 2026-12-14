import TFNP.Problems.GraphicalGame.Semantics

/-!
# Response bounds for two-action graphical equilibria

A well-supported equilibrium plays the better action purely if its
advantage exceeds the tolerance. At a Nash tolerance below one half,
a sufficiently large advantage forces a bias away from one half.
-/

namespace TFNP.GraphicalGame

open Polymatrix (InUnit)

theorem wellSupported_force_zero {ε p zero one : Rat} (unit : InUnit p)
    (equilibrium : Equilibrium.holds .wellSupported ε p zero one)
    (gap : ε < zero - one) : p = 0 := by
  exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge (equilibrium.1 h)) gap)) unit.1

theorem wellSupported_force_one {ε p zero one : Rat} (unit : InUnit p)
    (equilibrium : Equilibrium.holds .wellSupported ε p zero one)
    (gap : ε < one - zero) : p = 1 := by
  exact le_antisymm unit.2 (le_of_not_gt (fun h => (not_lt_of_ge (equilibrium.2 h)) gap))

theorem nash_bias_zero {δ p zero one : Rat} (positive : 0 < δ) (small : δ ≤ 1 / 6)
    (equilibrium : Equilibrium.holds .nash (1 / 2 - 3 * δ) p zero one)
    (low : one ≤ δ) (high : 1 - δ ≤ zero) : p ≤ 1 / 2 - δ := by
  by_contra failure
  have hp : 1 / 2 - δ < p := lt_of_not_ge failure
  have hgap : 1 - 2 * δ ≤ zero - one := by linarith
  have gapNonnegative : 0 ≤ zero - one := by linarith
  have halfNonnegative : 0 ≤ 1 / 2 - δ := by linarith
  have bound := mul_le_mul_of_nonneg_left hgap halfNonnegative
  have above := mul_le_mul_of_nonneg_right hp.le gapNonnegative
  have deviation := equilibrium.1
  nlinarith [sq_nonneg δ]

theorem nash_bias_one {δ p zero one : Rat} (positive : 0 < δ) (small : δ ≤ 1 / 6)
    (equilibrium : Equilibrium.holds .nash (1 / 2 - 3 * δ) p zero one)
    (low : zero ≤ δ) (high : 1 - δ ≤ one) : 1 / 2 + δ ≤ p := by
  have other : Equilibrium.holds .nash (1 / 2 - 3 * δ) (1 - p) one zero := by
    refine ⟨equilibrium.2, ?_⟩
    simpa only [sub_sub_cancel] using equilibrium.1
  have lower := nash_bias_zero positive small other low high
  linarith

theorem wellSupported_implies_nash {ε p zero one : Rat} (nonneg : 0 ≤ ε) (unit : InUnit p)
    (supported : Equilibrium.holds .wellSupported ε p zero one) :
    Equilibrium.holds .nash ε p zero one := by
  have gain (mass better worse : Rat) (bounded : InUnit mass)
      (allowed : 0 < mass → better - worse ≤ ε) : mass * (better - worse) ≤ ε := by
    by_cases positive : 0 < mass
    · calc
        _ ≤ mass * ε := mul_le_mul_of_nonneg_left (allowed positive) bounded.1
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right bounded.2 nonneg
        _ = _ := one_mul ε
    · have zero : mass = 0 := le_antisymm (le_of_not_gt positive) bounded.1
      simpa only [zero, zero_mul] using nonneg
  exact ⟨gain p zero one unit supported.1,
    gain (1 - p) one zero ⟨sub_nonneg.mpr unit.2, by linarith [unit.1]⟩
      (fun h => supported.2 (by linarith))⟩

theorem toleranceDenPositive {ε : Rational} (positive : 0 < ε.toRat) : 0 < ε.denominator := by
  by_contra! zero
  rw [Rational.toRat_eq_div, Nat.eq_zero_of_le_zero zero, Nat.cast_zero, div_zero] at positive
  exact (lt_irrefl 0) positive

end TFNP.GraphicalGame
