import TFNP.Reductions.LinearFixpointToBrouwer
import TFNP.Results.PPAD.LinearFixpoint.Hardness

/-! # PPAD-hardness of mesh Brouwer search via LinearFixpoint -/

namespace TFNP

theorem brouwer_ppadHard : PPADHard Brouwer.problem :=
  linearFixpoint_ppadHard.elim fun reduction => ⟨linearFixpointToBrouwerReduction.comp reduction⟩

end TFNP
