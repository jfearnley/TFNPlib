import TFNP.Classes.UEOPL

/-! # UniqueEndOfPotentialLine is in UEOPL

The identity reduction maps UniqueEndOfPotentialLine to the defining problem of UEOPL.
-/

namespace TFNP

theorem uniqueEndOfPotentialLine_inUEOPL : InUEOPL uniqueEndOfPotentialLine :=
  GeneratedBy.anchor uniqueEndOfPotentialLine

end TFNP
