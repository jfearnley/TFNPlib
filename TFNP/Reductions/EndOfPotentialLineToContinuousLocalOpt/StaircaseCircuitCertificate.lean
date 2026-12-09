import TFNP.Data.Circuit.BooleanToArithmeticCertificate
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCircuitProgram

/-! # PTime construction of the continuous arithmetic circuits -/

namespace TFNP.MeteredSubdivision

ptime_encoding staircaseCircuitInputEncoding : EndOfPotentialLine.Instance × BooleanCircuit

-- The instance builder links the compiled implementation of the probe cuts.
ptime_compile staircaseProbeCutsFor as staircaseProbeCutsFor
-- The final reduction composes the instance builder's TM certificate.
ptime_compile_compact staircaseInstanceDataFromProbe as staircaseInstanceDataFromProbe

end TFNP.MeteredSubdivision
