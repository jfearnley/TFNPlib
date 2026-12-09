import TFNP.Classes.PPAD

/-! # EndOfLine is in PPAD

The identity reduction maps EndOfLine to the defining problem of PPAD.
-/

namespace TFNP

theorem endOfLine_inPPAD : InPPAD endOfLine :=
  GeneratedBy.anchor endOfLine

end TFNP
