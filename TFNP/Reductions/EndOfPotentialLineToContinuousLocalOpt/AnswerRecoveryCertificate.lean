import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.AnswerRecovery
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseQueryCertificate
import TFNP.Data.RationalRounding

/-! # PTime recovery of the original EOPL answer -/

namespace TFNP.MeteredSubdivision

ptime_encoding staircaseRecoveryEncoding : EndOfPotentialLine.Instance × ContinuousLocalOpt.Answer

ptime_compile_compact [
  endpointIndex as endpointIndex,
  recoverAtRational as recoverAtRational,
  recoverStaircaseAnswer as recoverStaircaseAnswer
]

end TFNP.MeteredSubdivision
