import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.FixedMesaAssemblyCertificate
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PenaltyParameterCertificate
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PenaltyMap

/-! # Compose the certificates for the quadratic instance map -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open PTime PTime.Encoding PTime.TM Backpropagation

attribute [local irreducible] mesaOracleCircuit

private theorem realizeSectors_eq (x : EndOfPotentialLine.Instance) :
    realizeSectors x = canonicalSectors x := rfl

set_option maxHeartbeats 2000000 in
noncomputable def quadraticPenaltyMapCertificate
    (assembly : @Certificate EndOfPotentialLine.Instance (fun _ => List AffineGate)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => affineGateListEncoding)
      (fun x => assembleMesaCircuit (realizeSectors x))) :
    @Certificate EndOfPotentialLine.Instance (fun _ => QuadraticKKT.Instance)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => QuadraticKKT.Instance.binaryEncoding)
      quadraticPenaltyInstance := by
  let capacity : @Certificate EndOfPotentialLine.Instance (fun _ => Nat)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => natBinaryEncoding)
      (fun x => oracleCapacity (canonicalOracle x (false,false))) :=
    oracleCapacity_tm_certificate.comp (configureFixedCertificate false false)
  let gates : @Certificate EndOfPotentialLine.Instance (fun _ => List AffineGate)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => affineGateListEncoding)
      (fun x => assembleMesaCircuit (canonicalSectors x)) := by
    have same : (fun x => assembleMesaCircuit (canonicalSectors x)) =
        (fun x => assembleMesaCircuit (realizeSectors x)) :=
      funext (fun x => congrArg assembleMesaCircuit (realizeSectors_eq x).symm)
    rw [same]
    exact assembly
  let input : @Certificate EndOfPotentialLine.Instance (fun _ => Nat × List AffineGate)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => gateParameterInputEncoding)
      quadraticPenaltyInput :=
    capacity.pairConstructor gates (fun _ _ => rfl)
  exact (compilePenalty_tm_certificate.comp penaltyParameters_tm_certificate).comp input

end TFNP.QuadraticKKT.StaircaseSmoothing
