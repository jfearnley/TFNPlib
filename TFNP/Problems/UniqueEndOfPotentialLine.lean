import TFNP.Problems.EndOfPotentialLine

/-!
# UniqueEndOfPotentialLine

In addition to solving the underlying EndOfPotentialLine instance, an answer
can exhibit two active vertices with equal or interleaving potentials.
The proof of totality reuses an EndOfPotentialLine answer.

## References

Fearnley, Gordon, Mehta and Savani, Definition 12 of
[Unique End of Potential Line](https://arxiv.org/pdf/1811.03841v1).
The potential at the successor in UV3 is as described in Figure 2.
-/

namespace TFNP.UniqueEndOfPotentialLine

open PTime PTime.Encoding

abbrev Instance := EndOfPotentialLine.Instance

inductive Answer where
  | inherited (answer : EndOfPotentialLine.Answer)
  | overlappingPotentials (u v : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding checkInputEncoding : Instance × Answer

def check : Instance × Answer → Bool
  | (x, .inherited a) => EndOfPotentialLine.check (x, a)
  | (x, .overlappingPotentials u v) =>
    let su := x.line.successor.eval u
    let sv := x.line.successor.eval v
    let pu := x.value u
    let pv := x.value v
    x.valid && u.length == x.line.successor.inputWidth && v.length == x.line.successor.inputWidth &&
      !(u == v) && !(u == su) && !(v == sv) && (pu == pv || (pu < pv && pv < x.value su))

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 10 1).eval (EndOfPotentialLine.Instance.binaryEncoding.encode x).length := by
  have size := x.width_le_size
  cases a with
  | inherited a =>
    have h' := EndOfPotentialLine.problem.answer_length_le x a h
    change (EndOfPotentialLine.Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 6 1).eval (EndOfPotentialLine.Instance.binaryEncoding.encode x).length at h'
    simp only [TM.PolynomialBound.eval, pow_one] at h'
    change (constructor 0 (EndOfPotentialLine.Answer.binaryEncoding.encode a ++ [])).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_zero, List.length_cons,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega
  | overlappingPotentials u v =>
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at h
    have hu := h.1.1.1.1.1.2
    have hv := h.1.1.1.1.2
    change (constructor 1 (vertexEncoding.encode u ++ (vertexEncoding.encode v ++ []))).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_one, List.length_cons,
      List.length_nil, BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := EndOfPotentialLine.Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨10, 1⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0
      (EndOfPotentialLine.Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

theorem total : Total problem := by
  intro x
  obtain ⟨a, ha⟩ := EndOfPotentialLine.total x
  exact ⟨.inherited a, ha⟩

end TFNP.UniqueEndOfPotentialLine

namespace TFNP

def uniqueEndOfPotentialLine : TFNPProblem :=
  ⟨⟨UniqueEndOfPotentialLine.problem, ⟨UniqueEndOfPotentialLine.verifier⟩⟩,
    UniqueEndOfPotentialLine.total⟩

end TFNP
