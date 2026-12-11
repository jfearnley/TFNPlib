import TFNP.Core.Composition
import TFNP.Problems.SparseWinLoseBimatrix

/-!
# Sparse win–lose bimatrix equilibrium reduces to exact polymatrix equilibrium

Use the same two players and payoff matrices. From an exact well-supported
equilibrium, recover the same profile as an approximate Nash equilibrium
at the input's nonnegative tolerance.
-/

namespace TFNP.SparseWinLoseBimatrixToPolymatrixWSNE

open PTime.Encoding Polymatrix SparseWinLoseBimatrix

def gameData (x : Data) : Game := x.game

def build {accuracy : Nat → Rat} (x : Instance accuracy) : PolymatrixWSNE.Instance :=
  ⟨gameData x.val, x.property.1, x.property.2.1⟩

ptime_compile_compact gameData

theorem correct {accuracy : Nat → Rat} (nonnegative : ∀ n, 0 ≤ accuracy n)
    (x : Instance accuracy) (p : Profile)
    (accepted : PolymatrixWSNE.IsSolution Rational.zero (build x) p) :
    IsSolution x p := by
  have size := (PolymatrixWSNE.problem Rational.zero).answer_length_le (build x) p accepted
  have limit := polymatrix_bound_le_witnessLimit (build x)
  have bounded : probabilityProfileSize p ≤ witnessLimit x.val.game := by
    rw [probabilityProfileSize_eq]
    exact size.trans limit
  have checks := accepted
  change (PolymatrixWSNE.checkBudget x.val.game p &&
    checkSupportedProfile Rational.zero.normalize x.val.game p) = true at checks
  have den : 0 < x.val.tolerance.denominator :=
    ((Rational.valid_iff _).mp x.property.2.2.2.1).1
  have exactDen : 0 < Rational.zero.normalize.denominator :=
    ((Rational.valid_iff _).mp (Rational.normalize_valid Rational.zero)).1
  obtain ⟨mixed, exactSupported⟩ := (checkSupportedProfile_iff _ _ _ x.property.1 exactDen).mp
    (Bool.and_eq_true_iff.mp checks).2
  have support : x.val.game.WellSupported 0 p.toRat := by
    simpa only [Rational.normalize_toRat, Rational.toRat_zero] using exactSupported
  have epsNonneg : 0 ≤ x.val.tolerance.toRat := by
    rw [x.property.2.2.2.2]
    exact nonnegative _
  have nash := x.val.game.approximateNash_of_exactWellSupported p.toRat epsNonneg
    (checkMixedProfile_sound _ _ mixed) support
  unfold IsSolution check
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true bounded,
    (checkApproximateNash_iff _ _ _ x.property.1 den).mpr ⟨mixed, nash⟩⟩

end TFNP.SparseWinLoseBimatrixToPolymatrixWSNE

namespace TFNP

open SparseWinLoseBimatrixToPolymatrixWSNE in
def sparseWinLoseBimatrixToPolymatrixWSNEReduction (accuracy : Nat → Rat)
    (nonnegative : ∀ n, 0 ≤ accuracy n) :
    Reduction (SparseWinLoseBimatrix.problem accuracy) (PolymatrixWSNE.problem Rational.zero) where
  map := build
  recover := Prod.snd
  map_certified := ⟨retypeCertificate gameData_tm_certificate Subtype.val build
    (fun _ => rfl) (fun _ => rfl)⟩
  recover_certified := ⟨PairCertificate.second
    (SparseWinLoseBimatrix.instanceEncoding accuracy) Polymatrix.probabilityProfileEncoding⟩
  correct := correct nonnegative

end TFNP
