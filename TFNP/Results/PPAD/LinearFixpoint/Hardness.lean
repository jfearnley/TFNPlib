import TFNP.Results.PPAD.PolymatrixWSNE.Hardness
import TFNP.Problems.RestrictedPolymatrixWSNE.Quarter
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint

/-! # Exact rational piecewise-linear fixed points are PPAD-hard -/

namespace TFNP

theorem linearFixpoint_ppadHard : PPADHard linearFixpoint :=
  (polymatrixWSNE_ppadHard RestrictedPolymatrixWSNE.quarter (by
    norm_num [RestrictedPolymatrixWSNE.quarter, Rational.toRat_eq_div])).elim fun r =>
      ⟨(polymatrixWSNEToLinearFixpointReduction RestrictedPolymatrixWSNE.quarter (by
        norm_num [RestrictedPolymatrixWSNE.quarter, Rational.toRat_eq_div])).comp r⟩

end TFNP
