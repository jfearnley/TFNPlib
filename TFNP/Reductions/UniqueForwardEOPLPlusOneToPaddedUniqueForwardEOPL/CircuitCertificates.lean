import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.Programs

/-! # Certifying the padded line circuit programs -/

namespace TFNP.ForwardLinePadding

open PTime PTime.Encoding PTime.TM
open UniqueForwardEOPL (Instance)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding modeEncoding : Mode
ptime_encoding circuitProgramInputEncoding : Mode × Bits
ptime_compile circuitProgram as paddedLineCircuit
ptime_compile circuitInputs as paddedCircuitInputs
ptime_compile circuitOutputs as paddedCircuitOutputs

noncomputable def rawCertificate :
    @Certificate (Mode × Bits) (fun _ => Bits) circuitProgramInputEncoding (fun _ => Raw.encoding) circuitProgram :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp paddedLineCircuit_tm_certificate

end TFNP.ForwardLinePadding
