import TFNP.Data.Circuit.Boolean

/-!
# PureCircuit

A gate-constraint system can contain feedback. One gate produces each
variable, and each variable is assigned zero, one, or an indeterminate
value. This module uses the NOR and PURIFY basis.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Definition 1 and §2 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuit

open PTime PTime.Encoding

inductive Value where
  | zero | one | indeterminate
  deriving Repr, DecidableEq, BEq, BinaryEncoding

inductive Gate where
  | nor (left right output : Nat)
  | and (left right output : Nat)
  | not (input output : Nat)
  | purify (input left right : Nat)
  deriving Repr, DecidableEq, BinaryEncoding

structure Instance where
  nodes : List Unit
  gates : List Gate
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | assignment (values : List Value)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding assignmentEncoding : List Value
ptime_encoding gateListEncoding : List Gate
ptime_encoding checkInputEncoding : Instance × Answer

namespace Gate

def inputs : Gate → List Nat
  | .nor a b _ | .and a b _ => [a, b]
  | .not a _ | .purify a _ _ => [a]

def outputs : Gate → List Nat
  | .nor _ _ o | .and _ _ o | .not _ o => [o]
  | .purify _ a b => [a, b]

def wellFormed (n : Nat) (gate : Gate) : Bool :=
  let wires := gate.inputs ++ gate.outputs
  wires.all (· < n) && wires.dedup.length == wires.length

def baseGate : Gate → Bool
  | .nor .. | .purify .. => true
  | .and .. | .not .. => false

def read (values : List Value) (i : Nat) : Value :=
  values[i]?.getD .indeterminate

def acceptsNor (left right output : Value) : Bool :=
  if left == .one || right == .one then output == .zero
  else if left == .zero && right == .zero then output == .one
  else true

def acceptsAnd (left right output : Value) : Bool :=
  if left == .zero || right == .zero then output == .zero
  else if left == .one && right == .one then output == .one
  else true

def acceptsNot (input output : Value) : Bool :=
  match input with
  | .zero => output == .one
  | .one => output == .zero
  | .indeterminate => true

def acceptsPurify (input left right : Value) : Bool :=
  match input with
  | .zero => left == .zero && right == .zero
  | .one => left == .one && right == .one
  | .indeterminate => !(left == .indeterminate) || !(right == .indeterminate)

def accepts (values : List Value) : Gate → Bool
  | .nor a b o => acceptsNor (read values a) (read values b) (read values o)
  | .and a b o => acceptsAnd (read values a) (read values b) (read values o)
  | .not a o => acceptsNot (read values a) (read values o)
  | .purify a l r => acceptsPurify (read values a) (read values l) (read values r)

end Gate

def Instance.outputWires (x : Instance) : List Nat := x.gates.flatMap Gate.outputs

def Instance.valid (x : Instance) : Bool :=
  let n := x.nodes.length
  let outputs := x.outputWires
  x.gates.all (Gate.wellFormed n) && outputs.length == n && outputs.dedup.length == n

def Instance.validBase (x : Instance) : Bool :=
  x.valid && x.gates.all Gate.baseGate

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.validBase
  | (x, .assignment values) =>
      x.validBase && values.length == x.nodes.length && x.gates.all (Gate.accepts values)

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

theorem nodes_size (x : Instance) :
    4 * x.nodes.length + 1 ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨nodes, gates⟩
  change 4 * nodes.length + 1 ≤ (constructor 0
    (unitPortsEncoding.encode nodes ++ (BinaryEncoding.encode gates ++ []))).length
  rw [BooleanCircuit.unitList_encode, ← BooleanCircuit.encodeUnitList_length]
  simp only [constructor, List.length_append]
  omega

private theorem value_size (v : Value) : (Value.binaryEncoding.encode v).length ≤ 5 := by
  cases v
  · change (constructor 0 []).length ≤ 5
    simp [constructor, encodeNat_zero]
  · change (constructor 1 []).length ≤ 5
    simp [constructor, encodeNat_one]
  · change (constructor 2 []).length ≤ 5
    simp [constructor, encodeNat_two]

theorem assignment_size (values : List Value) :
    (assignmentEncoding.encode values).length ≤ 8 * values.length + 1 := by
  induction values with
  | nil =>
    change (constructor 0 []).length ≤ _
    simp [constructor, encodeNat_zero]
  | cons v values ih =>
    have headSize := value_size v
    change (constructor 1 (Value.binaryEncoding.encode v ++
      (assignmentEncoding.encode values ++ []))).length ≤ _
    simp only [constructor, List.length_append, encodeNat_one, List.length_cons, List.length_nil]
    omega

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 2 1).eval (Instance.binaryEncoding.encode x).length := by
  have size := nodes_size x
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega
  | assignment values =>
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at h
    have length := h.1.2
    have bound := assignment_size values
    change (constructor 1 (assignmentEncoding.encode values ++ [])).length ≤ _
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil,
      TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨2, 1⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.PureCircuit

namespace TFNP

def pureCircuit : FNPProblem := ⟨PureCircuit.problem, ⟨PureCircuit.verifier⟩⟩

end TFNP
