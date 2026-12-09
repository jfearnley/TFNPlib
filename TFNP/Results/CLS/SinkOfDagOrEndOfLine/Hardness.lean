import TFNP.Results.Containments

/-! # CLS-hardness of SinkOfDag-or-EndOfLine -/

namespace TFNP

theorem sinkOfDagOrEndOfLine_clsHard : CLSHard sinkOfDagOrEndOfLine := by
  apply GeneratedBy.subset_iff.mp
  rw [sinkOfDagOrEndOfLine_generates_ppad_inter_pls]
  exact cls_subset_ppad_inter_pls

end TFNP
