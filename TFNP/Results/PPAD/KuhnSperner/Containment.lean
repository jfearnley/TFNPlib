import TFNP.Classes.PPAD
import TFNP.Problems.KuhnSperner.Verifier
import TFNP.Reductions.KuhnSpernerToEndOfLine

/-! # Succinct Kuhn-Sperner search is in PPAD via the oriented facet walk -/

namespace TFNP

theorem kuhnSperner_inPPAD : InPPAD kuhnSperner := ⟨kuhnSpernerToEndOfLineReduction⟩

end TFNP
