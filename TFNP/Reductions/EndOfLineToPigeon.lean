import TFNP.Reductions.EndOfLineToPigeon.Circuit

/-!
# EndOfLine to Pigeon

Use the mutually consistent successor as the pigeonhole map, with a
self-loop on vertices without one. If zero already witnesses an inverse
failure, recovery returns zero regardless of the target answer.

## References

Papadimitriou, [On the complexity of the parity argument](https://doi.org/10.1006/jcss.1994.1004).
-/

namespace TFNP

open PTime.Encoding

namespace EndOfLineToPigeon

ptime_encoding recoveryEncoding : EndOfLine.Instance × Pigeon.Answer

ptime_compile_compact [build as build, recover as recover]

theorem correct (x : EndOfLine.Instance) (a : Pigeon.Answer) :
    Pigeon.IsSolution (build x) a → EndOfLine.IsSolution x (recover (x, a)) :=
  correct_of_eval x (build x) (build_correct x) a

end EndOfLineToPigeon

open EndOfLineToPigeon in
def endOfLineToPigeonReduction : Reduction EndOfLine.problem Pigeon.problem :=
  Reduction.ofCompiled build recover ⟨build_tm_certificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (EndOfLine.Instance.binaryEncoding.encode x ++
        (Pigeon.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
