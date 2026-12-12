import TFNP.Problems.QuadraticKKT

/-! # Polynomial-time verifier for exact quadratic KKT points -/

namespace TFNP.QuadraticKKT

open PTime.Encoding

ptime_compile_compact check as checkQuadraticKKT

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro g a
    change constructor 0 (Instance.binaryEncoding.encode g ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨checkQuadraticKKT_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.QuadraticKKT

namespace TFNP

def quadraticKKT : FNPProblem := ⟨QuadraticKKT.problem, ⟨QuadraticKKT.verifier⟩⟩

end TFNP
