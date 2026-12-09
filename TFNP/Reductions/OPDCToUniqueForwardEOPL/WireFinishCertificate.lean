import TFNP.Reductions.OPDCToUniqueForwardEOPL.WireProgram

/-! # Encoding the output of the OPDC circuit program -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding

ptime_encoding wireResultEncoding : WireResult
ptime_compile finishWireProgram as finishOPDCWireProgram

end TFNP.OPDC.SliceWalk
