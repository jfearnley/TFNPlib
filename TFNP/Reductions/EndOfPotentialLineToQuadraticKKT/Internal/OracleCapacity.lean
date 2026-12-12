import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOracleProgram

/-! # Polynomial-time capacity of a dyadic coefficient word -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open LinearFixpoint

def oracleCapacity (o : MesaOracle) : Nat := powerFor (2,o.coefficientWidth)

theorem oracleCapacity_eq (o : MesaOracle) : oracleCapacity o = 2^o.coefficientWidth.length :=
  powerFor_eq ..

ptime_compile oracleCapacity

end TFNP.QuadraticKKT.StaircaseSmoothing
