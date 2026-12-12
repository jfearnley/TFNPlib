import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.AssemblyEnvelope
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleCapacity

/-! # Correctness of the quadratic penalty instance and its recovery map -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa Backpropagation

noncomputable def quadraticPenaltyInput (x : EndOfPotentialLine.Instance) : Nat × List AffineGate :=
  (oracleCapacity (canonicalOracle x (false,false)),assembleMesaCircuit (canonicalSectors x))

noncomputable def quadraticPenaltyInstance (x : EndOfPotentialLine.Instance) : QuadraticKKT.Instance :=
  let info := penaltyParameters (quadraticPenaltyInput x)
  buildQuadratic info.1 info.2.1 info.2.2

theorem quadraticPenaltyInstance_correct (x : EndOfPotentialLine.Instance) (a : QuadraticKKT.Answer)
    (accepted : QuadraticKKT.IsSolution (quadraticPenaltyInstance x) a) :
    EndOfPotentialLine.IsSolution x (recoverQuadraticAnswer (x,a)) := by
  let o := canonicalOracle x (false,false)
  let gates := assembleMesaCircuit (canonicalSectors x)
  let cap := oracleCapacity o
  let noise := 4*(penaltyParameters (cap,gates)).2.2.toRat
  have ⟨_,_,_,positive,_,_,_,_,budget⟩ := penaltyParameters_properties cap gates
  have nonneg : 0 ≤ noise := by dsimp only [noise]; positivity
  have radius : 67108864*(((2^o.coefficientWidth.length : Nat) : Rat)+1)^2*noise ≤ 1 := by
    change 67108864*((cap : Rat)+1)^2*noise ≤ 1 at budget
    simpa only [cap,oracleCapacity_eq] using budget
  exact recoverMesaPenalty_correct (ι := ProbeTriple) o rfl gates cap
    (assembleMesaCircuit_ready (canonicalSectors x) (canonicalSectors_ready x)) (assembly_represents x noise nonneg radius)
    a accepted

end TFNP.QuadraticKKT.StaircaseSmoothing
