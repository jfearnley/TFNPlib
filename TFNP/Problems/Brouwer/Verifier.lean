import TFNP.Data.Circuit.RationalTrace
import TFNP.Problems.Brouwer

/-! # PTime verification of mesh Brouwer witnesses -/

namespace TFNP.Brouwer

open PTime.Encoding

ptime_encoding brouwerCheckEncoding : Instance × Answer

ptime_compile_compact [
  Sample.check as sampleCheck,
  approximate as checkApproximate,
  violatesLipschitz as checkLipschitzViolation,
  check as checkBrouwer
]

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical brouwerCheckEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨checkBrouwer_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.Brouwer

namespace TFNP

def brouwer : FNPProblem := ⟨Brouwer.problem, ⟨Brouwer.verifier⟩⟩

end TFNP
