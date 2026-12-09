import TFNP.Classes.PLS

/-! # LocalOpt is in PLS

The identity reduction maps LocalOpt to the defining problem of PLS.
-/

namespace TFNP

theorem localOpt_inPLS : InPLS localOpt :=
  GeneratedBy.anchor localOpt

end TFNP
