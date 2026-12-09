import TFNP.Data.Circuit.NandNetlist

/-! # Certified Boolean circuit lowering and output routing -/

namespace TFNP.BooleanCircuit

open PTime.Encoding

abbrev RoutedNand := List NandGate × List Nat

def routeNandNetlist (net : NandNetlist) : RoutedNand := routeOutputBlocks net.gates net.outputs

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding routedNandEncoding : RoutedNand
ptime_compile routeNandNetlist as routeNand
ptime_compile assembleNandNetlist as lowerToNand

end TFNP.BooleanCircuit
