import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SampleProgram
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseProbeCertificate

/-! # Polynomial-time computation of a smoothed staircase sample -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

ptime_encoding sampleBoxInputEncoding : EndOfPotentialLine.Instance × ScaledBox

ptime_compile_compact sampleBox as sampleBox

end TFNP.QuadraticKKT.StaircaseSmoothing
