import TFNP.Reductions.QuadraticKKTToLocalOpt.Circuits
import TFNP.Reductions.QuadraticKKTToLocalOpt.RecoveryCertificate

/-!
# Exact quadratic KKT reduces to LocalOpt

Search a dyadic mesh by one-coordinate moves. An accepted local optimum
has small projected-gradient residual, which permits exact recovery in
its affine region.
-/

namespace TFNP.QuadraticKKT.GridSearch

open PTime.Encoding

noncomputable def buildLocal (g : QuadraticKKT.Instance) : LocalOpt.Instance :=
  gridInstance (makeGrid g)

theorem buildLocal_correct (g : QuadraticKKT.Instance) (a : LocalOpt.Answer)
    (accepted : LocalOpt.IsSolution (buildLocal g) a) :
    QuadraticKKT.IsSolution g (recoverGrid (g,a)) := by
  cases valid : g.valid with
  | false => simp [recoverGrid_invalid g valid, QuadraticKKT.IsSolution, QuadraticKKT.check, valid]
  | true =>
    cases a with
    | invalidInstance =>
      simp [LocalOpt.IsSolution, LocalOpt.check, buildLocal, gridInstance_valid] at accepted
    | vertex w =>
      exact recoverGrid_correct g valid w (gridInstance_stable (makeGrid g) w accepted)

end TFNP.QuadraticKKT.GridSearch

namespace TFNP

open PTime.Encoding QuadraticKKT.GridSearch

noncomputable def quadraticKKTToLocalOptReduction : Reduction QuadraticKKT.problem LocalOpt.problem :=
  let input : PairInput QuadraticKKT.Instance.binaryEncoding LocalOpt.Answer.binaryEncoding :=
    PairInput.ofCanonical localRecoveryEncoding (by
      intro g a
      change constructor 0 (QuadraticKKT.Instance.binaryEncoding.encode g ++
        (LocalOpt.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  Reduction.ofCompiled buildLocal recoverGrid
    ⟨gridInstanceCertificate.comp prepareGrid_tm_certificate⟩ input ⟨recoverGridCertificate⟩ buildLocal_correct

end TFNP
