import TFNP.Problems.UniqueForwardEOPL

/-!
# PaddedUniqueForwardEOPL

A separate Boolean circuit marks the active vertices. The distinguished
vertex is active at potential zero. Each active vertex below the maximum
representable potential should have an active successor at the next
potential. A solution is an active vertex at the maximum, a failed step
below the maximum, or two active vertices with the same potential.

## References

Fearnley, Gordon, Mehta and Savani, Lemma 22 of
[Unique End of Potential Line](https://arxiv.org/abs/1811.03841).
The construction uses a forward line and a separate activity test so
the final vertex may be active without having an outgoing step.
-/

namespace TFNP.PaddedUniqueForwardEOPL

open PTime.Encoding
open LocalOpt (unsigned)

structure Instance where
  successor : BooleanCircuit
  potential : BooleanCircuit
  activity : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | lastOrBadStep (vertex : Bits)
  | duplicate (left right : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

def Instance.active (x : Instance) (v : Bits) : Bool := (x.activity.eval v).headD false

def Instance.value (x : Instance) (v : Bits) : Nat := unsigned (x.potential.eval v)

def Instance.lastValue (x : Instance) : Nat := unsigned (x.potential.outputs.map fun _ => true)

def Instance.valid (x : Instance) : Bool :=
  x.successor.validSelfMap && x.potential.valid && x.activity.valid &&
    x.potential.inputWidth == x.successor.inputWidth && x.activity.inputWidth == x.successor.inputWidth &&
    x.activity.outputWidth == 1 && x.active x.successor.zero && x.value x.successor.zero == 0

def Instance.follows (x : Instance) (v : Bits) : Bool :=
  let next := x.successor.eval v
  x.active next && x.value next == x.value v + 1

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .lastOrBadStep v) =>
    x.valid && v.length == x.successor.inputWidth && x.active v && (x.value v == x.lastValue || !x.follows v)
  | (x, .duplicate v w) =>
    x.valid && v.length == x.successor.inputWidth && w.length == x.successor.inputWidth &&
      x.active v && x.active w && v != w && x.value v == x.value w

def IsSolution (x : Instance) (answer : Answer) : Prop := check (x, answer) = true

theorem Instance.lastValue_eq (x : Instance) : x.lastValue = 2 ^ x.potential.outputWidth - 1 := by
  let wires := x.potential.outputs.map fun _ => true
  have zeros : unsigned (wires.map Bool.not) = 0 := by
    simp only [wires, List.map_map]
    induction x.potential.outputs with
    | nil => rfl
    | cons _ rest ih => exact ih
  have law := LocalOpt.unsigned_complement wires
  rw [zeros, List.length_map] at law
  change unsigned wires = 2 ^ x.potential.outputs.length - 1
  omega

theorem Instance.value_le_last (x : Instance) (v : Bits) : x.value v ≤ x.lastValue := by
  rw [Instance.lastValue_eq]
  have size := LocalOpt.unsigned_lt_pow (x.potential.eval v)
  rw [BooleanCircuit.eval_length] at size
  exact Nat.le_sub_one_of_lt size

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (PTime.TM.PolynomialBound.mk 10 1).eval (Instance.binaryEncoding.encode x).length := by
  have size : x.successor.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
    obtain ⟨s, p, active⟩ := x
    have width := s.inputWidth_le_size
    change s.inputWidth ≤ (constructor 0 (BooleanCircuit.binaryEncoding.encode s ++
      (BooleanCircuit.binaryEncoding.encode p ++ (BooleanCircuit.binaryEncoding.encode active ++ [])))).length
    simp only [constructor, List.length_append]
    omega
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp [constructor, encodeNat_zero, PTime.TM.PolynomialBound.eval]
    omega
  | lastOrBadStep v =>
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at h
    change (constructor 1 (vertexEncoding.encode v ++ [])).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_one, List.length_cons,
      List.length_nil, BooleanCircuit.vertex_size, PTime.TM.PolynomialBound.eval, pow_one]
    omega
  | duplicate v w =>
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at h
    change (constructor 2 (vertexEncoding.encode v ++ (vertexEncoding.encode w ++ []))).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_two, List.length_cons,
      List.length_nil, BooleanCircuit.vertex_size, PTime.TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨10, 1⟩
  answer_length_le := answer_length

theorem total : Total problem := by
  intro x
  change ∃ a : Answer, IsSolution x a
  by_cases valid : x.valid = true
  · have flags := valid
    simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at flags
    have selfMap : x.successor.outputWidth = x.successor.inputWidth := by
      have shape := flags.1.1.1.1.1.1.1
      simp only [BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at shape
      exact shape.2.symm
    have along (remaining : Nat) : ∀ v, v.length = x.successor.inputWidth → x.active v = true →
        x.lastValue - x.value v = remaining → ∃ a, IsSolution x a := by
      induction remaining with
      | zero =>
        intro v width active atEnd
        have last : x.value v = x.lastValue := by have limit := x.value_le_last v; omega
        exact ⟨.lastOrBadStep v, by simp [IsSolution, check, valid, width, active, last]⟩
      | succ n previous =>
        intro v width active beforeEnd
        by_cases follows : x.follows v = true
        · simp only [Instance.follows, Bool.and_eq_true, beq_iff_eq] at follows
          have nextWidth := (BooleanCircuit.eval_length x.successor v).trans selfMap
          exact previous _ nextWidth follows.1 (by rw [follows.2]; omega)
        · exact ⟨.lastOrBadStep v, by simp [IsSolution, check, valid, width, active, follows]⟩
    exact along _ x.successor.zero (by simp [BooleanCircuit.zero, BooleanCircuit.inputWidth]) flags.1.2 rfl
  · exact ⟨.invalidInstance, by simp [IsSolution, check, valid]⟩

end TFNP.PaddedUniqueForwardEOPL
