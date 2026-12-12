import TFNP.Data.Polymatrix.RoundedProfileSize
import TFNP.Problems.SparseWinLoseBimatrixWSNE.Budget

/-! # Rounding into the well-supported-equilibrium witness budget -/

namespace TFNP.SparseWinLoseBimatrixWSNE

open Polymatrix Polymatrix.GridRounding

/-- A uniform grid whose size is polynomial in the action count fits the
coordinate budget if its coefficient and degree satisfy these bounds. -/
theorem grid_fits (g : Game) (coefficient degree : Nat)
    (coefficientBound : 4 + 4 * coefficient ≤ profileCutoffCoefficient)
    (degreeBound : degree ≤ 40) :
    4 + 4 * (coefficient * (g.actionCount 0)^degree) ≤ g.profileCutoff := by
  rw [Game.profileCutoff_eq]
  let length := g.encodedSize + 1
  have one : 1 ≤ length := Nat.succ_le_succ (Nat.zero_le _)
  have big : 1 ≤ length^40 := Nat.one_le_pow _ _ one
  have power : (g.actionCount 0)^degree ≤ length^40 :=
    (Nat.pow_le_pow_left ((g.actionCount_le_size 0).trans (Nat.le_succ _)) degree).trans
      (Nat.pow_le_pow_right one degreeBound)
  calc
    _ ≤ 4 * length^40 + (4 * coefficient) * length^40 := by
      rw [← Nat.mul_assoc]
      exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ power)
    _ = (4 + 4 * coefficient) * length^40 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ coefficientBound

/-- Round a bimatrix profile from a stricter tolerance, checking
both the new deviation bounds and the encoded length. -/
theorem roundProfile_check_of_le {rows columns : List Unit} {a b : PayoffMatrix}
    {actions : Nat} (rowBound : rows.length ≤ actions) (colBound : columns.length ≤ actions) (grid : Nat) (gridPos : 0 < grid) {limit : Rat}
    (limitNonnegative : 0 ≤ limit)
    (boundA : ∀ i < rows.length, ∀ j < columns.length, |(a.entry i j).toRat| ≤ limit)
    (boundB : ∀ i < columns.length, ∀ j < rows.length, |(b.entry i j).toRat| ≤ limit)
    (valid : (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).valid = true)
    (fits : 4 + 4 * grid ≤ (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).profileCutoff)
    (ε δ : Rational) (εDen : 0 < ε.denominator) (δDen : 0 < δ.denominator)
    (tolerance : ε.toRat + 2 * (limit * (actions : Rat)^2 / grid) ≤ δ.toRat)
    (p : Profile) (accepted : checkSupportedProfile ε ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ p = true) :
    check ⟨⟨[rows, columns], [⟨0, 1, a, b⟩]⟩, δ⟩ (roundProfile grid p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  have mixed := ((checkSupportedProfile_iff ε g p valid εDen).mp accepted).1
  have bounded := roundProfile_size_le g grid gridPos fits p mixed
  have belowNash : probabilityProfileSize (roundProfile grid p) ≤ BimatrixNash.witnessLimit g := by
    rw [BimatrixNash.witnessLimit_eq]
    exact bounded.trans (Nat.mul_le_mul_right _
      (by decide : profileCutoffCoefficient + 8 ≤ 2 * profileCutoffCoefficient))
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (belowNash.trans (nashWitnessLimit_le g)),
    roundProfile_checked_of_le rowBound colBound grid gridPos limitNonnegative boundA boundB valid ε δ εDen δDen
      tolerance p accepted⟩

theorem roundProfile_check {rows columns : List Unit} {a b : PayoffMatrix}
    (size : rows.length = columns.length) (grid : Nat) (gridPos : 0 < grid) {limit : Rat}
    (limitNonnegative : 0 ≤ limit)
    (boundA : ∀ i < rows.length, ∀ j < columns.length, |(a.entry i j).toRat| ≤ limit)
    (boundB : ∀ i < columns.length, ∀ j < rows.length, |(b.entry i j).toRat| ≤ limit)
    (valid : (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).valid = true)
    (fits : 4 + 4 * grid ≤ (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).profileCutoff)
    (ε δ : Rational) (εDen : 0 < ε.denominator) (δDen : 0 < δ.denominator)
    (tolerance : ε.toRat + 2 * (limit * (columns.length : Rat)^2 / grid) ≤ δ.toRat)
    (p : Profile) (accepted : checkSupportedProfile ε ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ p = true) :
    check ⟨⟨[rows, columns], [⟨0, 1, a, b⟩]⟩, δ⟩ (roundProfile grid p) = true := by
  exact roundProfile_check_of_le size.le le_rfl grid gridPos limitNonnegative boundA boundB valid fits
    ε δ εDen δDen tolerance p accepted

end TFNP.SparseWinLoseBimatrixWSNE
