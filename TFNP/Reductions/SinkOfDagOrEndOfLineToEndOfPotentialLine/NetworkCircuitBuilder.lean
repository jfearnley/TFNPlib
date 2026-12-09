import TFNP.Reductions.LinearFixpointToEndOfLine.GridCircuitBuilder
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkWireFormat

/-! # Assemble the fixed-width circuits for the ranked network -/

namespace TFNP.PathCompression

open LinearFixpoint

abbrev NetworkCircuitData := GridCircuitData × GridCircuitData

def networkMode (source : GridSourceData) (potential : Bool) : GridSourceData :=
  (source.1 ++ [false,potential],source.2)

def completeNetworkData (input : GridCircuitData × GridSourceData) : NetworkCircuitData :=
  let (fixed,source) := input
  (completeGridCircuitData (fixed,networkMode source false),
    completeGridCircuitData (fixed,networkMode source true))

def networkClockAxes (data : NetworkCircuitData) : List Unit := data.1.inputAxes

def networkLineFrame (input : NetworkCircuitData × List Unit) : GridCircuitData × List Unit :=
  (input.1.1,input.2)

def networkRankFrame (input : NetworkCircuitData × List Unit) : GridCircuitData × List Unit :=
  (input.1.2,input.2)

def attachRank (input : EndOfLine.Instance × EndOfLine.Instance) : EndOfPotentialLine.Instance :=
  ⟨input.1,input.2.successor⟩

def networkCircuitsWithClock (input : NetworkCircuitData × List Unit) : EndOfPotentialLine.Instance :=
  attachRank (gridCircuitsWithClock (networkLineFrame input),gridCircuitsWithClock (networkRankFrame input))

theorem completeNetworkData_sameWidth (fixed : GridCircuitData) (source : GridSourceData) :
    (completeNetworkData (fixed,source)).1.inputAxes = (completeNetworkData (fixed,source)).2.inputAxes := by
  simp only [completeNetworkData,completeGridCircuitData,networkMode,List.map_append,List.append_assoc]
  rfl

end TFNP.PathCompression
