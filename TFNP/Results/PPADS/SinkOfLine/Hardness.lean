import TFNP.Classes.PPADS

/-! # SinkOfLine is PPADS-hard -/

namespace TFNP

theorem sinkOfLine_ppadsHard : PPADSHard sinkOfLine :=
  searchReduction_refl sinkOfLine

end TFNP
