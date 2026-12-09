import TFNP.Reductions.OPDCToUniqueForwardEOPL.WireProgram

/-! # Decode successor inputs and evaluate the wire potential separately -/

namespace TFNP.OPDC.SliceWalk

def potentialWireBits (input : Instance × Bits) : Bits := wirePotential input.1 input.2

def decodeSuccessorWire (input : Instance × Bits) : WireResult :=
  let (x, bits) := input
  (x, if x.valid && wireVertex x bits then .ok (decodeVertex x bits) else .error bits)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_compile potentialWireBits as potentialOPDCWire
ptime_compile decodeSuccessorWire as decodeOPDCSuccessorWire

end TFNP.OPDC.SliceWalk
