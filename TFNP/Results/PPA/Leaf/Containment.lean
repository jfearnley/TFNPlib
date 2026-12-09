import TFNP.Classes.PPA

/-! # Leaf is in PPA

The identity reduction maps Leaf to the defining problem of PPA.
-/

namespace TFNP

theorem leaf_inPPA : InPPA leaf :=
  GeneratedBy.anchor leaf

end TFNP
