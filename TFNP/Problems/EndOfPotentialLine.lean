import TFNP.Problems.EndOfLine
import TFNP.Problems.LocalOpt

/-!
# EndOfPotentialLine

Augment an EndOfLine instance with a circuit giving an unsigned potential.
An answer can witness a line inconsistency or a consistent nontrivial edge
on which the potential fails to increase.

## References

Fearnley, Gordon, Mehta and Savani, Definition 9 of
[Unique End of Potential Line](https://arxiv.org/pdf/1811.03841v1).
-/

namespace TFNP.EndOfPotentialLine

open PTime PTime.Encoding

structure Instance where
  line : EndOfLine.Instance
  potential : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | line (v : Bits)
  | potential (v : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding checkInputEncoding : Instance × Answer

def Instance.value (x : Instance) (v : Bits) : Nat :=
  (x.potential.eval v).foldl LocalOpt.unsignedStep 0

def Instance.valid (x : Instance) : Bool :=
  x.line.valid && x.potential.valid &&
    x.potential.inputWidth == x.line.successor.inputWidth && x.value x.line.zero == 0

def Instance.badPotential (x : Instance) (v : Bits) : Bool :=
  let successor := x.line.successor.eval v
  !(v == successor) && x.line.predecessor.eval successor == v &&
    x.value successor ≤ x.value v

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .line v) => x.valid && EndOfLine.check (x.line, .vertex v)
  | (x, .potential v) =>
      x.valid && v.length == x.line.successor.inputWidth && x.badPotential v

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

theorem Instance.width_le_size (x : Instance) :
    x.line.successor.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨line, potential⟩
  have h := line.width_le_size
  change line.successor.inputWidth ≤ (constructor 0 (EndOfLine.Instance.binaryEncoding.encode line ++
    (BooleanCircuit.binaryEncoding.encode potential ++ []))).length
  simp only [constructor, List.length_append]
  omega

theorem Instance.valid_line {x : Instance} (h : x.valid = true) : x.line.valid = true := by
  simp only [valid, Bool.and_eq_true] at h
  exact h.1.1.1

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 6 1).eval (Instance.binaryEncoding.encode x).length := by
  have size := x.width_le_size
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega
  | line v =>
    simp only [IsSolution, check, EndOfLine.check, Bool.and_eq_true, beq_iff_eq] at h
    have hv := h.2.1.2
    change (constructor 1 (vertexEncoding.encode v ++ [])).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_one, List.length_cons,
      List.length_nil, BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega
  | potential v =>
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at h
    have hv := h.1.2
    change (constructor 2 (vertexEncoding.encode v ++ [])).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_two, List.length_cons,
      List.length_nil, BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨6, 1⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

/-! ## Totality -/

theorem total : Total problem := by
  intro x
  by_cases valid : x.valid = true
  · obtain ⟨a, ha⟩ := EndOfLine.total x.line
    cases a with
    | invalidInstance =>
      change !x.line.valid = true at ha
      simp [x.valid_line valid] at ha
    | vertex v =>
      exact ⟨.line v, by
        change (x.valid && EndOfLine.check (x.line, .vertex v)) = true
        simp only [Bool.and_eq_true]
        exact ⟨valid, ha⟩⟩
  · exact ⟨.invalidInstance, by change !x.valid = true; simp [valid]⟩

end TFNP.EndOfPotentialLine

namespace TFNP

def endOfPotentialLine : TFNPProblem :=
  ⟨⟨EndOfPotentialLine.problem, ⟨EndOfPotentialLine.verifier⟩⟩, EndOfPotentialLine.total⟩

end TFNP
