import TFNP.Reductions.EndOfLineToStrongSperner.LabelCircuitBuilder

/-! # Polynomial-time construction of the clocked labeling circuit -/

namespace TFNP.PlanarPath

ptime_encoding labelSourceDataEncoding : LabelSourceData
ptime_encoding labelCircuitDataEncoding : LabelCircuitData
ptime_encoding labelCircuitSourceFrameEncoding : LabelCircuitData × LabelSourceData
ptime_encoding labelClockFrameEncoding : LabelCircuitData × List Unit

ptime_compile_compact [
  labelAxesOfSchedule as labelAxesOfSchedule,
  completeLabelCircuitData as completeLabelCircuitData,
  labelClockAxes as labelClockAxes,
  buildLabelCircuit as buildLabelCircuit
]

end TFNP.PlanarPath
