import TFNP.Classes.PPA

/-! # Leaf is PPA-hard

The defining problem reduces to itself by identity.
-/

namespace TFNP

theorem leaf_ppaHard : PPAHard leaf :=
  searchReduction_refl leaf

end TFNP
