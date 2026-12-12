import TFNP.Problems.PathPolymatrixNash
import TFNP.Results.PPAD.LinearFixpoint.Containment
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint

/-! # Exact Nash equilibrium on a path is in PPAD -/

namespace TFNP

theorem pathPolymatrixNash_inPPAD (maxActions : Nat) : InPPAD (pathPolymatrixNash maxActions) :=
  linearFixpoint_inPPAD.elim fun r =>
    ⟨r.comp (PolymatrixWSNEToLinearFixpoint.reductionFor (PathPolymatrixNash.WellFormed maxActions)
      (fun _ h => h.1) Rational.zero (by
        rw [Rational.toRat_eq_div]
        change (0 : Rat) ≤ 0 / 1
        rw [zero_div]))⟩

end TFNP
