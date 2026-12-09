import TFNP.Reductions.EndOfLineToLeaf.Circuit

/-!
# EndOfLine to Leaf

Subdivide every mutually consistent nontrivial directed edge once. The
undirected graph has an original vertex for each input vertex and one
additional vertex for each possible midpoint.

## References

Papadimitriou, [On the complexity of the parity argument](https://doi.org/10.1006/jcss.1994.1004).
-/

namespace TFNP

open PTime.Encoding

namespace EndOfLineToLeaf

ptime_encoding recoveryEncoding : EndOfLine.Instance × Leaf.Answer

ptime_compile build as build
ptime_compile recover as recover

theorem correct (x : EndOfLine.Instance) (a : Leaf.Answer) :
    Leaf.IsSolution (build x) a → EndOfLine.IsSolution x (recover (x, a)) :=
  correct_of_layout x (build x) (build_layout x) a

end EndOfLineToLeaf

open EndOfLineToLeaf in
def endOfLineToLeafReduction : Reduction EndOfLine.problem Leaf.problem :=
  Reduction.ofCompiled build recover ⟨build_tm_certificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (EndOfLine.Instance.binaryEncoding.encode x ++
        (Leaf.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
