import TFNP.Reductions.RePolymatrixToReBimatrix.Construction

/-!
# Conditioning a bimatrix profile on a player's primary pair

For each original polymatrix player, find the corresponding primary pair
on its side of the bimatrix game. Normalize the probability of action one
by the total mass on the pair. Section B.2 ensures the pair has positive
mass when the target strategy is sufficiently well supported.
-/

namespace TFNP.RePolymatrixToReBimatrix

open Polymatrix
open RestrictedPolymatrixWSNE (GameData)

/-- Condition on a primary pair, using a ratio with a common denominator. -/
def conditionalOne (zero one : Rational) : Rational :=
  let total := zero.addRaw one
  (⟨one.numerator * Int.ofNat zero.denominator, total.numerator.natAbs⟩ : Rational).normalize

theorem conditionalOne_toRat (zero one : Rational)
    (zeroDen : 0 < zero.denominator) (oneDen : 0 < one.denominator)
    (positive : 0 < zero.toRat + one.toRat) :
    (conditionalOne zero one).toRat = one.toRat / (zero.toRat + one.toRat) := by
  let total := zero.addRaw one
  have den := Rational.addRaw_pos zeroDen oneDen
  have value : total.toRat = zero.toRat + one.toRat := Rational.addRaw_toRat zeroDen oneDen
  have totalDen : (0 : Rat) < (total.denominator : Rat) := by exact_mod_cast den
  have totalNum : 0 < total.numerator := by
    have h : 0 < total.toRat := value.symm ▸ positive
    rw [Rational.toRat_eq_div] at h
    have num : (0 : Rat) < total.numerator := by
      simpa only [zero_mul] using (lt_div_iff₀ totalDen).mp h
    exact_mod_cast num
  unfold conditionalOne
  rw [Rational.normalize_toRat, Rational.toRat_eq_div, ← value]
  have numAbs : (total.numerator.natAbs : Rat) = (total.numerator : Rat) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : Int => (z : Rat)) (Int.natAbs_of_nonneg totalNum.le)
  change (↑(one.numerator * Int.ofNat zero.denominator) : Rat) / ↑total.numerator.natAbs =
    one.toRat / total.toRat
  rw [numAbs, Rational.toRat_eq_div one, Rational.toRat_eq_div total]
  have hOne : (one.denominator : Rat) ≠ 0 := by exact_mod_cast oneDen.ne'
  have hZero : (zero.denominator : Rat) ≠ 0 := by exact_mod_cast zeroDen.ne'
  have hNum : (total.numerator : Rat) ≠ 0 := by exact_mod_cast totalNum.ne'
  simp only [Int.cast_mul]
  change (one.numerator : Rat) * zero.denominator / total.numerator =
    ((one.numerator : Rat) / one.denominator) /
      ((total.numerator : Rat) / ((zero.denominator * one.denominator : Nat) : Rat))
  push_cast
  field_simp

def recoverProfile (input : GameData × Profile) : RePolymatrix.Answer :=
  let x := input.1
  let p := input.2
  let left := side x false
  let right := side x true
  (List.range x.game.players.length).map fun i =>
    let color := colorAt x.colors i
    let player := if color then 1 else 0
    let pair := if color then right.idxOf i else left.idxOf i
    conditionalOne (p.prob player (2 * pair)) (p.prob player (2 * pair + 1))

end TFNP.RePolymatrixToReBimatrix
