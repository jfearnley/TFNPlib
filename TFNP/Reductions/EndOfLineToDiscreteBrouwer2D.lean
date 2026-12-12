import TFNP.Reductions.EndOfLineToDiscreteBrouwer2D.Synthesis
import TFNP.Reductions.EndOfLineToDiscreteBrouwer2D.Recovery
import TFNP.Problems.DiscreteBrouwer2D.Verifier

/-!
# EndOfLine reduces to two-dimensional discrete Brouwer

Use the planar routing of Chen and Deng, which is shared with the
StrongSperner reduction. The circuit labels a binary grid and a
trichromatic unit square gives a solution to the original line problem.
-/

namespace TFNP

open PTime.Encoding EndOfLineToDiscreteBrouwer2D

ptime_encoding discreteBrouwerRecoveryInput : EndOfLine.Instance × DiscreteBrouwer2D.Answer

noncomputable def endOfLineToDiscreteBrouwer2DReduction : Reduction endOfLine discreteBrouwer2D :=
  let input : PairInput EndOfLine.Instance.binaryEncoding DiscreteBrouwer2D.Answer.binaryEncoding :=
    PairInput.ofCanonical discreteBrouwerRecoveryInput (by
      intro x a
      change constructor 0 (EndOfLine.Instance.binaryEncoding.encode x ++
        (DiscreteBrouwer2D.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  Reduction.ofCompiled build recover ⟨buildCertificate⟩ input ⟨recover_tm_certificate⟩
    (fun x a => recover_correct x (build x) (build_valid x) rfl (build_eval x) a)

end TFNP
