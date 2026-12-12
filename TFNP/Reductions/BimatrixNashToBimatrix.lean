import TFNP.Problems.Bimatrix
import TFNP.Core.Composition

/-!
# Approximate bimatrix Nash equilibrium reduces to exact bimatrix equilibrium

Keep the two payoff matrices and drop the tolerance. Every exact
equilibrium within the target coordinate budget is an approximate
equilibrium within the source profile budget for any nonnegative tolerance.
-/

namespace TFNP.BimatrixNashToBimatrix

open PTime.Encoding Polymatrix BimatrixNash

def gameData (x : Data) : Game := x.game

def build {accuracy : Nat → Rat} (x : Instance accuracy) : Bimatrix.Instance :=
  ⟨gameData x.val, x.property.1, x.property.2.1⟩

ptime_compile_compact gameData

private theorem build_certified (accuracy : Nat → Rat) :
    Certified (problem accuracy).encoding Bimatrix.problem.encoding build :=
  ⟨retypeCertificate gameData_tm_certificate Subtype.val build (fun _ => rfl) (fun _ => rfl)⟩

private theorem correct {accuracy : Nat → Rat} (nonnegative : ∀ n, 0 ≤ accuracy n)
    (x : Instance accuracy) (z : Bimatrix.Answer)
    (accepted : Bimatrix.IsSolution (build x) z) : IsSolution x z := by
  obtain ⟨_, mixed, supported⟩ := (Bimatrix.isSolution_iff _ _).mp accepted
  have bounded := Bimatrix.probabilityProfileSize_le _ _ accepted
  have tolerancePos := ((Rational.valid_iff _).mp x.property.2.2.1).1
  have εNonneg : 0 ≤ x.val.tolerance.toRat := by
    rw [x.property.2.2.2]
    exact nonnegative _
  have nash := x.val.game.approximateNash_of_exactWellSupported z.toRat εNonneg
    (checkMixedProfile_sound _ _ mixed) supported
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true bounded,
    (checkApproximateNash_iff _ _ _ x.property.1 tolerancePos).mpr ⟨mixed, nash⟩⟩

end TFNP.BimatrixNashToBimatrix

namespace TFNP

open BimatrixNashToBimatrix in
def bimatrixNashToBimatrixReduction (accuracy : Nat → Rat) (nonnegative : ∀ n, 0 ≤ accuracy n) :
    Reduction (BimatrixNash.problem accuracy) Bimatrix.problem where
  map := build
  recover := Prod.snd
  map_certified := build_certified accuracy
  recover_certified := ⟨PairCertificate.second _ _⟩
  correct := correct nonnegative

end TFNP
