import TFNP.Classes.PPP

/-! # Pigeon is PPP-hard

The defining problem reduces to itself by identity.
-/

namespace TFNP

theorem pigeon_pppHard : PPPHard pigeon :=
  searchReduction_refl pigeon

end TFNP
