import TFNP.Classes.PPADS
import TFNP.Classes.PPP
import TFNP.Reductions.SinkOfLineToPigeon

/-! # SinkOfLine is in PPP, and PPADS is contained in PPP -/

namespace TFNP

theorem sinkOfLine_inPPP : InPPP sinkOfLine :=
  ⟨sinkOfLineToPigeonReduction⟩

theorem ppads_subset_ppp : PPADS ⊆ PPP :=
  GeneratedBy.subset_iff.mpr sinkOfLine_inPPP

end TFNP
