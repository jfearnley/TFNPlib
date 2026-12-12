import TFNP.Data.Polymatrix.NashConversion.Size
import TFNP.Problems.BimatrixWSNE

/-! # Recovering a checked well-supported answer from an approximate Nash answer -/

namespace TFNP.BimatrixWSNE

open Polymatrix
open BimatrixNash (Data)

/-- Reallocation at positive tolerance ε turns an accepted ε²/8-Nash
answer into an accepted ε-well-supported answer for the same game. -/
theorem convertSolution_checked {accuracy : Nat → Rat} (x : Data) (p : Answer)
    (wellFormed : BimatrixNash.WellFormed accuracy x) (bounded : UnitPayoffs x.game)
    (accepted : BimatrixNash.check x p = true) (ε : Rational) (valid : ε.valid = true)
    (positive : 0 < ε.toRat) (tolerance : x.tolerance.toRat = ε.toRat ^ 2 / 8) :
    check ⟨x.game, ε⟩ (NashConversion.convertProfile ε x.game p) = true := by
  obtain ⟨gameValid, ⟨two, e, edges, left, right⟩, toleranceValid, _⟩ := wellFormed
  obtain ⟨size, nash⟩ := Bool.and_eq_true_iff.mp accepted
  have tolerancePos := ((Rational.valid_iff _).mp toleranceValid).1
  have εPos := ((Rational.valid_iff _).mp valid).1
  obtain ⟨mixed, approximate⟩ := (checkApproximateNash_iff _ _ _ gameValid tolerancePos).mp nash
  have edgeMem : e ∈ x.game.edges := by simp [edges]
  obtain ⟨leftPayoffs, rightPayoffs⟩ := bounded e edgeMem
  rw [left, right] at leftPayoffs rightPayoffs
  rw [tolerance] at approximate
  have supported := NashConversion.convertProfile_correct _ e two edges left right
    leftPayoffs rightPayoffs ε εPos positive p gameValid mixed approximate
  have bounded := NashConversion.convertProfile_size_le ε x.game p (BimatrixNash.witnessLimit x.game)
    (of_decide_eq_true size) (Bool.and_eq_true_iff.mp supported).1
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true bounded, supported⟩

end TFNP.BimatrixWSNE
