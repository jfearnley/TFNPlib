import TFNP.Problems.OPDC

/-! # Polynomial-time verification of OPDC witnesses -/

namespace TFNP.OPDC

open PTime.Encoding

ptime_encoding checkInputEncoding : Instance × Answer
ptime_compile_compact check as check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++
      (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.OPDC

namespace TFNP

def opdc : FNPProblem := ⟨OPDC.problem, ⟨OPDC.verifier⟩⟩

end TFNP
