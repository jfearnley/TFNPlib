import TFNP.Classes.UEOPL

/-! # UniqueEndOfPotentialLine is UEOPL-hard

The defining problem reduces to itself by identity.
-/

namespace TFNP

theorem uniqueEndOfPotentialLine_ueoplHard : UEOPLHard uniqueEndOfPotentialLine :=
  searchReduction_refl uniqueEndOfPotentialLine

end TFNP
