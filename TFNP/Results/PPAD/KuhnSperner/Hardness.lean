import TFNP.Reductions.BrouwerToKuhnSperner
import TFNP.Results.PPAD.Brouwer.Hardness

/-! # PPAD-hardness of succinct Kuhn-Sperner search via Brouwer -/

namespace TFNP

theorem kuhnSperner_ppadHard : PPADHard KuhnSperner.problem :=
  brouwer_ppadHard.elim fun reduction => ⟨brouwerToKuhnSpernerReduction.comp reduction⟩

end TFNP
