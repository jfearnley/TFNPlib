import TFNP.Classes.PPAD

/-! # EndOfLine is PPAD-hard

The defining problem reduces to itself by identity.
-/

namespace TFNP

theorem endOfLine_ppadHard : PPADHard endOfLine :=
  searchReduction_refl endOfLine

end TFNP
