import TFNP.Problems.KuhnSperner

/-! # PTime verification of a fully labeled Kuhn simplex -/

namespace TFNP.KuhnSperner

open PTime.Encoding

ptime_encoding kuhnSpernerCheckEncoding : Instance × Answer

ptime_compile color as kuhnSpernerColor
ptime_compile simplexCheck as kuhnSpernerSimplexCheck
ptime_compile check as checkKuhnSperner

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical kuhnSpernerCheckEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨checkKuhnSperner_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.KuhnSperner

namespace TFNP

def kuhnSperner : FNPProblem := ⟨KuhnSperner.problem, ⟨KuhnSperner.verifier⟩⟩

end TFNP
