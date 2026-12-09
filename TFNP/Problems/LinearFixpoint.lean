import TFNPStaged.LinearFixpoint

namespace TFNP.LinearFixpoint

open PTime PTime.Encoding RationalCircuit

/-! ## Solution verifier -/

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.LinearFixpoint

namespace TFNP

def linearFixpoint : FNPProblem := ⟨LinearFixpoint.problem, ⟨LinearFixpoint.verifier⟩⟩

end TFNP
