import TFNP.Classes.PLS

/-! # LocalOpt is PLS-hard

The defining problem reduces to itself by identity.
-/

namespace TFNP

theorem localOpt_plsHard : PLSHard localOpt :=
  searchReduction_refl localOpt

end TFNP
