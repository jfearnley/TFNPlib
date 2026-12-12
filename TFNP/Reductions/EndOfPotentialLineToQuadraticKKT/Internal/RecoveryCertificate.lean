import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.Recovery
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.AnswerRecoveryCertificate

/-! # Polynomial-time recovery of the metered endpoint -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

ptime_encoding quadraticRecoveryEncoding : EndOfPotentialLine.Instance × QuadraticKKT.Answer

ptime_compile_compact recoverQuadraticAnswer as recoverQuadraticAnswer

end TFNP.QuadraticKKT.StaircaseSmoothing
