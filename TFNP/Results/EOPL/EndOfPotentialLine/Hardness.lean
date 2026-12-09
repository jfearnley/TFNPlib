import TFNP.Classes.EOPL

/-! # EndOfPotentialLine is EOPL-hard

The defining problem reduces to itself by identity.
-/

namespace TFNP

theorem endOfPotentialLine_eoplHard : EOPLHard endOfPotentialLine :=
  searchReduction_refl endOfPotentialLine

end TFNP
