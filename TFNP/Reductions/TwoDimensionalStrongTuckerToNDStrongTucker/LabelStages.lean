import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.AxisPlanCertificate
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.AxisTraceCertificate
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldCertificates

/-! # Compute coordinates, axis traces, and labels in separate passes -/

namespace TFNP.StrongTuckerFolding

open PTime PTime.Encoding PTime.TM

abbrev AxisTraceSeed := SquarePlan × List Nat
abbrev AxisTracePair := AxisTrace × AxisTrace

def prepareAxisTraces (input : Tucker.Instance × Bits) : AxisTraceSeed :=
  let plan := squarePlan input.1
  (plan, decodeSlots (gridBoundsOfPlan plan) input.2)

def seedAxisTraces (input : SquarePlan × Bits) : AxisTraceSeed :=
  (input.1, decodeSlots (gridBoundsOfPlan input.1) input.2)

def traceInstance (input : Tucker.Instance × Bits) : Tucker.Instance := input.1

def traceBits (input : Tucker.Instance × Bits) : Bits := input.2

def horizontalTraceInput (input : AxisTraceSeed) : AxisTraceInput :=
  let (plan, point) := input
  (plan, point[0]?.getD 0, (point.drop 2).take plan.steps.length)

def verticalTraceInput (input : AxisTraceSeed) : AxisTraceInput :=
  let (plan, point) := input
  (plan, point[1]?.getD 0, (point.drop 2).drop plan.steps.length)

def labelTraceCircuit (input : Tucker.Instance × Bits) : BooleanCircuit := input.1.labeling

def traceSlotTicks (input : Tucker.Instance × Bits) : List Unit := GridCoordinates.slotTicks input.1.bounds

def traceCoordinates (input : List Unit × AxisTracePair) : Bits :=
  GridCoordinates.encode input.1 [input.2.1.1, input.2.2.1]

def traceAxes (input : List Unit × AxisTracePair) : AxisTracePair := input.2

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding axisTraceSeedEncoding : AxisTraceSeed
ptime_encoding axisTraceSeedInputEncoding : SquarePlan × Bits
ptime_encoding axisTracePairEncoding : AxisTracePair
ptime_encoding traceTicksEncoding : List Unit
ptime_encoding traceCoordinateInputEncoding : List Unit × AxisTracePair
ptime_encoding tracedLabelEncoding : Bits × AxisTracePair
ptime_compile seedAxisTraces
ptime_compile traceInstance
ptime_compile traceBits
ptime_compile horizontalTraceInput
ptime_compile verticalTraceInput
ptime_compile labelTraceCircuit
ptime_compile traceSlotTicks
ptime_compile traceCoordinates
ptime_compile traceAxes

end TFNP.StrongTuckerFolding
