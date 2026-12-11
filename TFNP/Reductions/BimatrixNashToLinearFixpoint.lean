import TFNP.Problems.BimatrixNash
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint

/-!
# Ordinary bimatrix equilibrium reduces to a linear fixed point

Use the game circuit for the corresponding two-player polymatrix game.
Its projection onto the probability simplices works with arbitrary
rational payoff entries. A fixed point recovers an exact well-supported
equilibrium, which also satisfies the input's nonnegative Nash tolerance.
-/

namespace TFNP.BimatrixNashToLinearFixpoint

open PTime.Encoding Polymatrix BimatrixNash

def gameData (x : Data) : Game := x.game

def build {accuracy : Nat → Rat} (x : Instance accuracy) : LinearFixpoint.Instance :=
  buildLinearFixpoint (gameData x.val)

def recover {accuracy : Nat → Rat} (p : Instance accuracy × LinearFixpoint.Answer) : Profile :=
  recoverFixedPoint (gameData p.1.val, p.2)

ptime_compile_compact gameData

private theorem dataCertified (accuracy : Nat → Rat) :
    Certified (problem accuracy).encoding Game.binaryEncoding (fun x => gameData x.val) :=
  ⟨retypeCertificate gameData_tm_certificate Subtype.val _ (fun _ => rfl) (fun _ => rfl)⟩

private theorem correct {accuracy : Nat → Rat} (nonnegative : ∀ n, 0 ≤ accuracy n)
    (x : Instance accuracy) (z : LinearFixpoint.Answer)
    (accepted : LinearFixpoint.IsSolution (build x) z) : IsSolution x (recover (x, z)) := by
  let g := x.val.game
  let p := recover (x, z)
  have checks : (PolymatrixWSNE.checkBudget g p &&
      checkSupportedProfile Rational.zero.normalize g p) = true :=
    PolymatrixWSNEToLinearFixpoint.recoveredProfile_checked Rational.zero (by simp) g x.property.1 z accepted
  have tolerancePos := ((Rational.valid_iff _).mp x.property.2.2.1).1
  have exactPos := ((Rational.valid_iff _).mp (Rational.normalize_valid Rational.zero)).1
  obtain ⟨mixed, supported⟩ := (checkSupportedProfile_iff _ _ _ x.property.1 exactPos).mp
    (Bool.and_eq_true_iff.mp checks).2
  have size := PolymatrixWSNE.probabilityProfileSize_le_of_budget g p (Bool.and_eq_true_iff.mp checks).1 mixed
  have bounded : probabilityProfileSize p ≤ witnessLimit g := by
    rw [witnessLimit_eq]
    apply size.trans
    exact Nat.mul_le_mul_right _ (by decide : profileCutoffCoefficient + 8 ≤ 2 * profileCutoffCoefficient)
  have support : g.WellSupported 0 p.toRat := by
    simpa only [Rational.normalize_toRat, Rational.toRat_zero] using supported
  have εNonneg : 0 ≤ x.val.tolerance.toRat := by
    rw [x.property.2.2.2]
    exact nonnegative _
  have nash := g.approximateNash_of_exactWellSupported p.toRat εNonneg
    (checkMixedProfile_sound _ _ mixed) support
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true bounded,
    (checkApproximateNash_iff _ _ _ x.property.1 tolerancePos).mpr ⟨mixed, nash⟩⟩

end TFNP.BimatrixNashToLinearFixpoint

namespace TFNP

open PTime.Encoding Polymatrix BimatrixNashToLinearFixpoint

def bimatrixNashToLinearFixpointReduction (accuracy : Nat → Rat) (nonnegative : ∀ n, 0 ≤ accuracy n) :
    Reduction (BimatrixNash.problem accuracy) LinearFixpoint.problem where
  map := build
  recover := recover
  map_certified := (dataCertified accuracy).elim fun cert =>
    ⟨buildLinearFixpoint_tm_certificate.comp cert⟩
  recover_certified := by
    obtain ⟨project⟩ := dataCertified accuracy
    let source := (BimatrixNash.problem accuracy).encoding
    let answer := LinearFixpoint.problem.answerEncoding
    have gameAndAnswer := PairCertificate.pair
      (project.comp (PairCertificate.first source answer))
      (PairCertificate.second source answer)
    have recoverGame := PolymatrixWSNEToLinearFixpoint.gameRecoveryInput.adapt recoverFixedPoint_tm_certificate
    exact ⟨recoverGame.comp gameAndAnswer⟩
  correct := correct nonnegative

end TFNP
