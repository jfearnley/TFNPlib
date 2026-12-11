import TFNP.Problems.SinkOfLine

/-!
# EndOfLine to SinkOfLine

Reuse the instance and recover the same answer. Every SinkOfLine answer
satisfies the corresponding EndOfLine answer check.
-/

namespace TFNP

def endOfLineToSinkOfLineReduction : Reduction EndOfLine.problem SinkOfLine.problem where
  map := id
  recover := Prod.snd
  map_certified := ⟨PTime.TM.Certificate.identity EndOfLine.problem.encoding⟩
  recover_certified :=
    ⟨PairCertificate.second EndOfLine.problem.encoding EndOfLine.problem.answerEncoding⟩
  correct _ _ := SinkOfLine.isSolution_endOfLine

end TFNP
