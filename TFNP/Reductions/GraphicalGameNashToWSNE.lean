import TFNP.Core.Composition
import TFNP.Problems.GraphicalGame.Tolerance

/-! # A well-supported equilibrium is an approximate Nash equilibrium at the same tolerance -/

namespace TFNP.GraphicalGame

open PTime.TM

noncomputable def nashToWellSupported (ε : Rational) (den : 0 < ε.denominator) (nonneg : 0 ≤ ε.toRat)
    (admissible : Game → Prop) (valid : ∀ g, admissible g → g.valid = true) :
    Reduction (problemFor .nash ε admissible) (problemFor .wellSupported ε admissible) where
  map := id
  recover := Prod.snd
  map_certified := ⟨Certificate.identity (instanceEncodingFor admissible)⟩
  recover_certified := ⟨PairCertificate.second (instanceEncodingFor admissible) profileEncoding⟩
  correct g p accepted := by
    have checked := (check_iff (kind := .wellSupported) den (valid g.val g.property)).mp accepted
    apply (check_iff (kind := .nash) den (valid g.val g.property)).mpr
    refine ⟨checked.1, fun i hi => ?_⟩
    exact wellSupported_implies_nash nonneg
      (probabilityAt_unit (Bool.and_eq_true_iff.mp checked.1.1).2 i).2 (checked.2 i hi)

end TFNP.GraphicalGame
