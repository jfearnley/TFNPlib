import TFNP.Results.UEOPL.OPDC.Containment
import TFNP.Results.UEOPL.OPDC.Hardness

/-! # One-Permutation Discrete Contraction is UEOPL-complete -/

namespace TFNP

theorem opdc_ueoplComplete : UEOPLComplete opdc := ⟨opdc_inUEOPL, opdc_ueoplHard⟩

end TFNP
