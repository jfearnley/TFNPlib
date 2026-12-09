import TFNP.Data.Circuit.RationalTrace
import TFNP.Problems.ContinuousLocalOpt

/-! # PTime verification of bounded continuous local optimization -/

namespace TFNP.ContinuousLocalOpt

open PTime.Encoding

-- The verifier can link the compiled rational trace checker.
ptime_compile_compact checkBounded as checkBounded

def verifier : Verifier problem where
  check := checkBounded
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++
      (AnswerData.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨checkBounded_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.ContinuousLocalOpt

namespace TFNP

def continuousLocalOptVerified : FNPProblem :=
  ⟨ContinuousLocalOpt.problem, ⟨ContinuousLocalOpt.verifier⟩⟩

end TFNP
