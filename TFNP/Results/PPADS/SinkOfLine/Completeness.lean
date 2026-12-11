import TFNP.Results.PPADS.SinkOfLine.Containment
import TFNP.Results.PPADS.SinkOfLine.Hardness

/-! # PPADS-completeness of SinkOfLine -/

namespace TFNP

theorem sinkOfLine_ppadsComplete : PPADSComplete sinkOfLine :=
  ⟨sinkOfLine_inPPADS, sinkOfLine_ppadsHard⟩

end TFNP
