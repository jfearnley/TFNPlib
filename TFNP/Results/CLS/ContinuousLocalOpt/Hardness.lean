import TFNP.Classes.CLS

/-! # ContinuousLocalOpt is CLS-hard by identity -/

namespace TFNP

theorem continuousLocalOpt_clsHard : CLSHard continuousLocalOpt :=
  searchReduction_refl continuousLocalOpt

end TFNP
