import TFNP.Core.Encodings

/-!
# Typed search problems

The length of every accepted answer is polynomial in the length of the
encoded instance. A verified problem also supplies an efficient Boolean
checker for the entire solution relation.
-/

namespace TFNP

open PTime
open PTime.Encoding (BinaryEncoding)

structure Problem where
  Instance : Type
  Answer : Type
  encoding : BinaryEncoding Instance
  answerEncoding : BinaryEncoding Answer
  IsSolution : Instance → Answer → Prop
  answerBound : TM.PolynomialBound
  answer_length_le : ∀ x a, IsSolution x a →
    (answerEncoding.encode a).length ≤ answerBound.eval (encoding.encode x).length

structure Verifier (A : Problem) where
  check : A.Instance × A.Answer → Bool
  input : PairInput A.encoding A.answerEncoding
  certified : Certified input.encoding Encoding.boolBinaryEncoding check
  correct : ∀ x a, check (x, a) = true ↔ A.IsSolution x a

def Total (A : Problem) : Prop := ∀ x, ∃ a, A.IsSolution x a

abbrev FNPProblem := {A : Problem // Nonempty (Verifier A)}
abbrev TFNPProblem := {A : FNPProblem // Total A.val}

end TFNP
