import TFNP.Problems.DiscreteBrouwer2D

/-! # Certified verifier for two-dimensional discrete Brouwer -/

namespace TFNP.DiscreteBrouwer2D

open PTime.Encoding

ptime_compile check as checkDiscreteBrouwer

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro g a
    change constructor 0 (Instance.binaryEncoding.encode g ++
      (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨checkDiscreteBrouwer_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.DiscreteBrouwer2D

namespace TFNP

def discreteBrouwer2D : FNPProblem := ⟨DiscreteBrouwer2D.problem, ⟨DiscreteBrouwer2D.verifier⟩⟩

end TFNP
