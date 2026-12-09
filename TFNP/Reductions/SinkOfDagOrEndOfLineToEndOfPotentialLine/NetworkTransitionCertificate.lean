import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkStepCertificate
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkTransition

/-! # Certify the network's fixed-width wire program -/

namespace TFNP.PathCompression

ptime_encoding networkProgramInputEncoding : NetworkProgramInput
ptime_compile packCursor as packCursor
ptime_compile unpackCursor as unpackCursor
ptime_compile cursorPotential as cursorPotential
ptime_compile networkTransitionProgram as networkTransitionProgram

end TFNP.PathCompression
