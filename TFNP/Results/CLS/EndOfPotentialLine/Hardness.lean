import TFNP.Results.Containments

/-! # CLS-hardness of EndOfPotentialLine -/

namespace TFNP

theorem endOfPotentialLine_clsHard : CLSHard endOfPotentialLine :=
  GeneratedBy.subset_iff.mp cls_subset_eopl

end TFNP
