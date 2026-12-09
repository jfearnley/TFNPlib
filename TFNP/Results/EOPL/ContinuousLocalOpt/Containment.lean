import TFNP.Results.Containments

/-! # ContinuousLocalOpt is in EOPL -/

namespace TFNP

theorem continuousLocalOpt_inEOPL : InEOPL continuousLocalOpt :=
  GeneratedBy.subset_iff.mp cls_subset_eopl

end TFNP
