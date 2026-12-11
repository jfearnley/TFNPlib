import TFNP.Problems.ReBimatrix
import TFNP.Reductions.BimatrixNashToBimatrix

/-!
# Restricted bimatrix equilibrium reduces to exact bimatrix equilibrium

Keep both payoff matrices and return the exact equilibrium unchanged.
At any nonnegative tolerance it is a well-supported equilibrium of the
restricted game, and the exact verifier's budget fits the source budget.
-/

namespace TFNP.ReBimatrixToBimatrix

open PTime.Encoding Polymatrix

def build {accuracy : Nat → Rat} (x : ReBimatrix.Instance accuracy) : Bimatrix.Instance :=
  ⟨BimatrixNashToBimatrix.gameData x.val, x.property.1.1, x.property.1.2.1⟩

private theorem build_certified (accuracy : Nat → Rat) :
    Certified (ReBimatrix.problem accuracy).encoding Bimatrix.problem.encoding build :=
  ⟨retypeCertificate BimatrixNashToBimatrix.gameData_tm_certificate Subtype.val build
    (fun _ => rfl) (fun _ => rfl)⟩

/-- The budget for reallocated profiles includes the ordinary Nash budget. -/
private theorem nashWitnessLimit_le (g : Game) :
    BimatrixNash.witnessLimit g ≤ SparseWinLoseBimatrixWSNE.witnessLimit g := by
  unfold SparseWinLoseBimatrixWSNE.witnessLimit
  let n := g.encodedSize + 1
  have positive : 0 < n := Nat.zero_lt_succ _
  let size := BimatrixNash.witnessLimit g
  have inner : size ≤ 11 + 4 * (size * n) :=
    (Nat.le_mul_of_pos_right size positive).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_add_left ..))
  calc
    size ≤ n * (11 + 4 * (size * n)) := inner.trans (Nat.le_mul_of_pos_left _ positive)
    _ ≤ 4 + n * (11 + 4 * (size * n)) := Nat.le_add_left ..
    _ ≤ n * (4 + n * (11 + 4 * (size * n))) := Nat.le_mul_of_pos_left _ positive
    _ ≤ 1 + _ := Nat.le_add_left ..

private theorem correct {accuracy : Nat → Rat} (nonnegative : ∀ n, 0 ≤ accuracy n)
    (x : ReBimatrix.Instance accuracy) (z : Bimatrix.Answer)
    (accepted : Bimatrix.IsSolution (build x) z) :
    (ReBimatrix.problem accuracy).IsSolution x z := by
  obtain ⟨_, mixed, supported⟩ := (Bimatrix.isSolution_iff _ _).mp accepted
  have bounded := (Bimatrix.probabilityProfileSize_le _ _ accepted).trans
    (nashWitnessLimit_le x.val.game)
  have den := ((Rational.valid_iff _).mp x.property.1.2.2.1).1
  have ε : 0 ≤ x.val.tolerance.toRat := by
    rw [x.property.1.2.2.2]
    exact nonnegative _
  have supported' : x.val.game.WellSupported x.val.tolerance.toRat z.toRat :=
    fun i hi a ha b hb h => (supported i hi a ha b hb h).trans ε
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true bounded,
    (checkSupportedProfile_iff _ _ _ x.property.1.1 den).mpr ⟨mixed, supported'⟩⟩

end TFNP.ReBimatrixToBimatrix

namespace TFNP

open ReBimatrixToBimatrix in
def reBimatrixToBimatrixReduction (accuracy : Nat → Rat) (nonnegative : ∀ n, 0 ≤ accuracy n) :
    Reduction (ReBimatrix.problem accuracy) Bimatrix.problem where
  map := build
  recover := Prod.snd
  map_certified := build_certified accuracy
  recover_certified := ⟨PairCertificate.second _ _⟩
  correct := correct nonnegative

end TFNP
