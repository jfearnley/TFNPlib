import TFNP.Problems.Brouwer.Verifier
import TFNP.Reductions.BrouwerToKuhnSperner
import TFNP.Results.PPAD.KuhnSperner.Containment

/-! # Mesh Brouwer search is in PPAD via the succinct Kuhn triangulation -/

namespace TFNP

theorem brouwer_inPPAD : InPPAD brouwer :=
  kuhnSperner_inPPAD.elim fun reduction => ⟨reduction.comp brouwerToKuhnSpernerReduction⟩

end TFNP
