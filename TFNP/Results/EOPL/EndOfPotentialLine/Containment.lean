import TFNP.Classes.EOPL

/-! # EndOfPotentialLine is in EOPL

The identity reduction maps EndOfPotentialLine to the defining problem of EOPL.
-/

namespace TFNP

theorem endOfPotentialLine_inEOPL : InEOPL endOfPotentialLine :=
  GeneratedBy.anchor endOfPotentialLine

end TFNP
