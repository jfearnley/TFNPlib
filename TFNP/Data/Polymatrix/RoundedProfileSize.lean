import TFNP.Data.Polymatrix.RoundedProfile
import TFNP.Problems.PolymatrixWSNE

/-!
# Encoding budget for a rounded profile

Each rounded probability is canonical and has denominator at most
the grid size. Its numerator is nonnegative and at most its
denominator. The witness size therefore depends on the grid and the
game dimensions, independently of the input probabilities' bit lengths.
-/

namespace TFNP.Polymatrix.GridRounding

private theorem bitCount_le (n : Nat) : Rational.bitCount n ≤ n := by
  rw [Rational.bitCount]
  split
  · omega
  · rename_i positive
    have smaller := Nat.div_lt_self (Nat.pos_of_ne_zero positive) (by decide : 1 < 2)
    have ih := bitCount_le (n / 2)
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by decide)

private theorem gridDenominator_le {grid ticks : Nat} (positive : 0 < grid) :
    (gridProbability grid ticks).denominator ≤ grid := by
  simp only [gridProbability, Rational.normalize, beq_iff_eq, positive.ne', ↓reduceIte]
  exact Nat.div_le_self _ _

private theorem probabilitySize_le {q : Rational} {grid : Nat} (good : Rational.probability q = true)
    (den : q.denominator ≤ grid) : q.encodedLength ≤ 4 + 4 * grid := by
  simp only [Rational.probability, Bool.and_eq_true, decide_eq_true_eq] at good
  have cap : q.numerator.natAbs ≤ q.denominator := by
    apply Int.ofNat_le.mp
    rw [Int.natAbs_of_nonneg good.1.2]
    exact good.2
  unfold Rational.encodedLength
  have n := (bitCount_le _).trans (cap.trans den)
  have d := (bitCount_le _).trans den
  omega

theorem roundProfile_coordinate_budget (g : Game) (grid : Nat) (positive : 0 < grid)
    (fits : 4 + 4 * grid ≤ g.profileCutoff) (p : Profile) (checked : checkMixedProfile g p = true) :
    PolymatrixWSNE.checkBudget g (roundProfile grid p) = true := by
  let out := roundProfile grid p
  have mixed := (roundProfile_mixed g grid positive p checked).1
  have probabilities := checkMixedProfile_probabilities g out mixed
  simp only [PolymatrixWSNE.checkBudget, List.all_eq_true, decide_eq_true_eq]
  intro row hrow q hq
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hrow
  have rowEq : out.row i = row := by
    rw [Profile.row, List.getElem?_eq_getElem hi, Option.getD_some, eq]
  have good := probabilities i q (rowEq.symm ▸ hq)
  have member := hq
  rw [← rowEq, roundProfile_row, roundRow] at member
  obtain ⟨ticks, _, rfl⟩ := List.mem_map.mp member
  exact (probabilitySize_le good (gridDenominator_le positive)).trans fits

theorem roundProfile_size_le (g : Game) (grid : Nat) (positive : 0 < grid)
    (fits : 4 + 4 * grid ≤ g.profileCutoff) (p : Profile) (checked : checkMixedProfile g p = true) :
    probabilityProfileSize (roundProfile grid p) ≤ (profileCutoffCoefficient + 8) * (g.encodedSize + 1)^42 :=
  PolymatrixWSNE.probabilityProfileSize_le_of_budget g _
    (roundProfile_coordinate_budget g grid positive fits p checked)
    (roundProfile_mixed g grid positive p checked).1

end TFNP.Polymatrix.GridRounding
