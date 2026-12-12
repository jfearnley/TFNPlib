import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PenaltyMapCertificate
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ParityBlockCertificate
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.RecoveryCertificate

/-!
# EndOfPotentialLine reduces to exact quadratic KKT

The map samples a smoothed staircase with a Boolean oracle. The four
parity sectors form a clipped mesa envelope, and the quadratic penalizes
violations of the gate equations. Any accepted KKT point reveals a
recoverable endpoint. The target uses exact rational points in the unit
box. Recovery also handles a source for which the input checks already
provide an EndOfPotentialLine answer.

## Reference

Fearnley, Goldberg, Hollender and Savani, Theorem 2.1 of
[The Complexity of Computing KKT Solutions of Quadratic Programs](https://arxiv.org/html/2311.13738v2#S2).
-/

namespace TFNP

open PTime.Encoding PTime.TM QuadraticKKT.StaircaseSmoothing QuadraticKKT.Backpropagation

attribute [local irreducible] parityBlockCertificate canonicalAssemblyCertificate
  quadraticPenaltyMapCertificate recoverQuadraticAnswer_tm_certificate

/-! ## Certified reduction -/

private noncomputable def quadraticAnswerFrame :
    PairInput EndOfPotentialLine.Instance.binaryEncoding QuadraticKKT.Answer.binaryEncoding :=
  PairInput.ofCanonical quadraticRecoveryEncoding (by
    intro x a
    change constructor 0 (EndOfPotentialLine.Instance.binaryEncoding.encode x ++
      (QuadraticKKT.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])

/-! ## Public reduction -/

noncomputable def endOfPotentialLineToQuadraticKKTReduction :
    Reduction EndOfPotentialLine.problem QuadraticKKT.problem := by
  let forward : Certified EndOfPotentialLine.problem.encoding QuadraticKKT.problem.encoding
      quadraticPenaltyInstance :=
    ⟨quadraticPenaltyMapCertificate (canonicalAssemblyCertificate parityBlockCertificate)⟩
  exact Reduction.ofCompiled quadraticPenaltyInstance recoverQuadraticAnswer
    forward quadraticAnswerFrame ⟨recoverQuadraticAnswer_tm_certificate⟩
    quadraticPenaltyInstance_correct

end TFNP
