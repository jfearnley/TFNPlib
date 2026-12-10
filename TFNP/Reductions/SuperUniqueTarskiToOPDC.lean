import TFNP.Reductions.SuperUniqueTarskiToOPDC.Recovery

/-!
# Super-Unique-Tarski reduces to One-Permutation Discrete Contraction

Each direction compares one input coordinate to the corresponding circuit
output. Opposing adjacent directions give an upward and a downward point in
the corresponding prefix slice. Projecting their images keeps the fixed
suffix even when the circuit changes those coordinates. The images then give
a monotonicity violation or a pair witnessing non-uniqueness.

## References

John Fearnley and Rahul Savani, Lemma 9 of
[Super Unique Tarski is in UEOPL](https://arxiv.org/abs/2411.05666v3).
-/

namespace TFNP.SuperUniqueTarskiToOPDC

open PTime.Encoding

ptime_encoding recoveryEncoding : SuperUniqueTarski.Instance × OPDC.Answer

ptime_compile_compact [build as build, recover as recover]

end TFNP.SuperUniqueTarskiToOPDC

namespace TFNP

open PTime.Encoding SuperUniqueTarskiToOPDC in
def superUniqueTarskiToOPDCReduction : Reduction SuperUniqueTarski.problem OPDC.problem :=
  Reduction.ofCompiled build recover ⟨build_tm_certificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (SuperUniqueTarski.Instance.binaryEncoding.encode x ++
        (OPDC.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
