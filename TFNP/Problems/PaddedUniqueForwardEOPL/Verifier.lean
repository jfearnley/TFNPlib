import TFNP.Problems.PaddedUniqueForwardEOPL

/-! # Polynomial-time verification for padded forward lines -/

namespace TFNP.PaddedUniqueForwardEOPL

open PTime.Encoding

ptime_encoding checkInputEncoding : Instance × Answer
ptime_compile_compact check as checkPaddedLine

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨checkPaddedLine_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.PaddedUniqueForwardEOPL

namespace TFNP

def paddedUniqueForwardEOPL : TFNPProblem :=
  ⟨⟨PaddedUniqueForwardEOPL.problem, ⟨PaddedUniqueForwardEOPL.verifier⟩⟩, PaddedUniqueForwardEOPL.total⟩

end TFNP
