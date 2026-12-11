import TFNP.Data.Polymatrix.NashConversion.Executable
import TFNP.Problems.SparseWinLoseBimatrix

/-! # Recovering well-supported equilibria in sparse win–lose games -/

namespace TFNP.SparseWinLoseBimatrix

open Polymatrix

/-- Any accepted sparse approximate Nash equilibrium at squared tolerance
yields a checked well-supported equilibrium after reallocating mass. -/
theorem convertSolution_supported {accuracy : Nat → Rat} (x : Instance accuracy) (p : Answer)
    (solution : BimatrixNash.IsSolution x p) (ε : Rational) (valid : ε.valid = true)
    (positive : 0 < ε.toRat) (tolerance : x.val.tolerance.toRat = ε.toRat ^ 2 / 8) :
    checkSupportedProfile ε x.val.game (NashConversion.convertProfile ε x.val.game p) = true := by
  obtain ⟨gameValid, ⟨two, e, edges, left, right⟩, toleranceValid, _⟩ := x.property.1
  have tolerancePos := ((Rational.valid_iff _).mp toleranceValid).1
  have εPos := ((Rational.valid_iff _).mp valid).1
  obtain ⟨mixed, approximate⟩ := (checkApproximateNash_iff _ _ _ gameValid tolerancePos).mp
    (Bool.and_eq_true_iff.mp solution).2
  obtain ⟨leftPayoffs, rightPayoffs⟩ := payoffMatrices_unit x.val.game e two edges x.property.2
  rw [tolerance] at approximate
  exact NashConversion.convertProfile_correct _ e two edges left right
    (fun a _ b _ => leftPayoffs a b) (fun a _ b _ => rightPayoffs a b)
    ε εPos positive p gameValid mixed approximate

end TFNP.SparseWinLoseBimatrix
