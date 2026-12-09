import TFNP.Results.PPP.Pigeon.Containment
import TFNP.Results.PPP.Pigeon.Hardness

/-! # PPP-completeness of Pigeon -/

namespace TFNP

theorem pigeon_pppComplete : PPPComplete pigeon :=
  ⟨pigeon_inPPP, pigeon_pppHard⟩

end TFNP
