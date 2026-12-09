import TFNP.Classes.PPP

/-! # Pigeon is in PPP

The identity reduction maps Pigeon to the defining problem of PPP.
-/

namespace TFNP

theorem pigeon_inPPP : InPPP pigeon :=
  GeneratedBy.anchor pigeon

end TFNP
