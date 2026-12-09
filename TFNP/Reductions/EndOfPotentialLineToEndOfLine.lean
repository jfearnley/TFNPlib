import TFNP.Problems.EndOfPotentialLine

/-!
# EndOfPotentialLine to EndOfLine

Project the underlying successor and predecessor circuits. An EndOfLine
solution on a valid source instance supplies an R1 answer.

## References

Fearnley, Gordon, Mehta and Savani, Definition 9 and its discussion in
[Unique End of Potential Line](https://arxiv.org/pdf/1811.03841v1).
-/

namespace TFNP

open PTime.Encoding

namespace EndOfPotentialLineToEndOfLine

ptime_encoding recoveryEncoding : EndOfPotentialLine.Instance × EndOfLine.Answer

def map (input : EndOfPotentialLine.Instance) : EndOfLine.Instance := input.line

def recover (input : EndOfPotentialLine.Instance × EndOfLine.Answer) :
    EndOfPotentialLine.Answer :=
  if input.1.valid then
    match input.2 with
    | .invalidInstance => .invalidInstance
    | .vertex v => .line v
  else .invalidInstance

ptime_compile_compact [map, recover]

theorem correct (x : EndOfPotentialLine.Instance) (answer : EndOfLine.Answer)
    (h : EndOfLine.IsSolution (map x) answer) :
    EndOfPotentialLine.IsSolution x (recover (x, answer)) := by
  by_cases valid : x.valid = true
  · cases answer with
    | invalidInstance =>
      change !x.line.valid = true at h
      simp [x.valid_line valid] at h
    | vertex v =>
      simpa [EndOfPotentialLine.IsSolution, EndOfPotentialLine.check, recover, valid, map, EndOfLine.IsSolution] using h
  · simp [EndOfPotentialLine.IsSolution, EndOfPotentialLine.check, recover, valid]

end EndOfPotentialLineToEndOfLine

open EndOfPotentialLineToEndOfLine in
def endOfPotentialLineToEndOfLineReduction : Reduction EndOfPotentialLine.problem EndOfLine.problem :=
  Reduction.ofCompiled map recover ⟨map_tm_certificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (EndOfPotentialLine.Instance.binaryEncoding.encode x ++
        (EndOfLine.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
