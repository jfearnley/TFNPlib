import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOracleProgram

/-! # Polynomial-time address width and oracle record assembly -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

def oracleFromFields (input : EndOfPotentialLine.Instance × List Unit × Bool × Bool) : MesaOracle :=
  ⟨input.1,input.2.1,input.2.2.1,input.2.2.2⟩

ptime_encoding oracleWidthEncoding : List Unit
ptime_encoding oracleFieldsEncoding : EndOfPotentialLine.Instance × List Unit × Bool × Bool
ptime_compile_compact mesaAddressWidth as mesaAddressWidth
ptime_compile oracleFromFields

end TFNP.QuadraticKKT.StaircaseSmoothing
