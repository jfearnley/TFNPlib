import TFNP.Results.PPAD.RestrictedPolymatrixWSNE.Containment
import TFNP.Problems.RestrictedPolymatrixWSNE.Quarter
import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE

/-! # Restricted Pure-Circuit is in PPAD via the one-quarter equilibrium problem -/

namespace TFNP

theorem restrictedPureCircuit_inPPAD : InPPAD restrictedPureCircuit :=
  (restrictedPolymatrixWSNE_inPPAD RestrictedPolymatrixWSNE.quarter (by norm_num [RestrictedPolymatrixWSNE.quarter, Rational.toRat_eq_div])).elim fun r =>
    ⟨r.comp (restrictedPureCircuitToRestrictedPolymatrixWSNEReduction
      RestrictedPolymatrixWSNE.quarter (by norm_num [RestrictedPolymatrixWSNE.quarter, Rational.toRat_eq_div]))⟩

end TFNP
