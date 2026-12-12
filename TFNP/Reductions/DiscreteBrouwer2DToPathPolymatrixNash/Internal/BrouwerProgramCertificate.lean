import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

/-! # Polynomial-time construction of the width-eight program -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

ptime_compile evaluateGate as evaluateGateProgram
ptime_compile takeDigit as takeDigitProgram
ptime_compile sample as sampleProgram
set_option exponentiation.threshold 2048 in
ptime_compile_compact compile as compileProgram

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
