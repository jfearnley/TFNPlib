import TFNP.Problems.UniqueEndOfPotentialLine

/-!
# UniqueEndOfPotentialLine to EndOfPotentialLine

The instance is unchanged. Every answer allowed by the target is allowed
by the source. See the proof of containment following Definition 12 in
Fearnley, Gordon, Mehta and Savani,
[Unique End of Potential Line](https://arxiv.org/pdf/1811.03841v1).
-/

namespace TFNP

open PTime.Encoding

namespace UniqueEndOfPotentialLineToEndOfPotentialLine

ptime_encoding recoveryEncoding : UniqueEndOfPotentialLine.Instance × EndOfPotentialLine.Answer

def recover (input : UniqueEndOfPotentialLine.Instance × EndOfPotentialLine.Answer) :
    UniqueEndOfPotentialLine.Answer := .inherited input.2

ptime_compile_compact recover

end UniqueEndOfPotentialLineToEndOfPotentialLine

def uniqueEndOfPotentialLineToEndOfPotentialLineReduction :
    Reduction UniqueEndOfPotentialLine.problem EndOfPotentialLine.problem :=
  Reduction.ofCompiled id UniqueEndOfPotentialLineToEndOfPotentialLine.recover
    ⟨PTime.TM.Certificate.identity EndOfPotentialLine.Instance.binaryEncoding⟩
    (PairInput.ofCanonical UniqueEndOfPotentialLineToEndOfPotentialLine.recoveryEncoding (by
      intro x a
      change constructor 0 (EndOfPotentialLine.Instance.binaryEncoding.encode x ++
        (EndOfPotentialLine.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl))
    ⟨UniqueEndOfPotentialLineToEndOfPotentialLine.recover_tm_certificate⟩
    (fun _ _ ha => ha)

end TFNP
