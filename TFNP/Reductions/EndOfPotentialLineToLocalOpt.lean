import TFNP.Reductions.EndOfPotentialLineToLocalOpt.Circuit

/-!
# EndOfPotentialLine to LocalOpt

An improving potential edge is a descending cost move. Isolated vertices
move to the distinguished source at lower cost. Each local optimum
therefore supplies a line inconsistency or a potential violation.

## References

Fearnley, Gordon, Mehta and Savani, the discussion following Definition 9 of
[Unique End of Potential Line](https://arxiv.org/pdf/1811.03841v1).
-/

namespace TFNP

open PTime.Encoding

namespace EndOfPotentialLineToLocalOpt

ptime_encoding recoveryEncoding : EndOfPotentialLine.Instance × LocalOpt.Answer

ptime_compile build as build
ptime_compile recover as recover

theorem correct (x : EndOfPotentialLine.Instance) (a : LocalOpt.Answer) :
    LocalOpt.IsSolution (build x) a → EndOfPotentialLine.IsSolution x (recover (x, a)) :=
  correct_of_layout x (build x) (build_layout x) a

end EndOfPotentialLineToLocalOpt

open EndOfPotentialLineToLocalOpt in
def endOfPotentialLineToLocalOptReduction :
    Reduction EndOfPotentialLine.problem LocalOpt.problem :=
  Reduction.ofCompiled build recover ⟨build_tm_certificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (EndOfPotentialLine.Instance.binaryEncoding.encode x ++
        (LocalOpt.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
