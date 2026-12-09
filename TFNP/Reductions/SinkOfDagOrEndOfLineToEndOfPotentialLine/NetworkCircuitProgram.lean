import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkCircuitBuilder
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.CursorCorrespondence

/-! # Certified stages for construction of the ranked-network circuits -/

namespace TFNP.PathCompression

open LinearFixpoint

def networkLineData (data : NetworkCircuitData) : GridCircuitData := data.1
def networkRankData (data : NetworkCircuitData) : GridCircuitData := data.2

ptime_encoding networkSourceEncoding : Source
ptime_encoding networkCircuitDataEncoding : NetworkCircuitData
ptime_encoding networkAttachRankEncoding : EndOfLine.Instance × EndOfLine.Instance

ptime_compile networkWireAxes as networkWireAxes
ptime_compile networkData as networkData
ptime_compile completeNetworkData as completeNetworkData
ptime_compile networkLineData
ptime_compile networkRankData
ptime_compile attachRank as attachRank

end TFNP.PathCompression
