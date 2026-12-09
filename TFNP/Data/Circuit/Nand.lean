import TFNP.Data.Circuit.Boolean

/-! # Expanding Boolean gates into NOT and NAND formulas -/

namespace TFNP.BooleanCircuit

open PTime.Encoding

inductive Wire where
  | input (index : Nat)
  | gate (index : Nat)
  deriving Repr, DecidableEq, BinaryEncoding

def Wire.read (inputs values : Bits) : Wire → Bool
  | .input i => inputs[i]?.getD false
  | .gate i => values[i]?.getD false

inductive NandFormula where
  | wire (wire : Wire)
  | invert (argument : NandFormula)
  | nand (left right : NandFormula)
  deriving Repr, DecidableEq, BinaryEncoding

def NandFormula.eval (read : Wire → Bool) : NandFormula → Bool
  | .wire w => read w
  | .invert a => !(a.eval read)
  | .nand a b => !(a.eval read && b.eval read)

def NandFormula.conj (a b : NandFormula) : NandFormula := .invert (.nand a b)

def NandFormula.disj (a b : NandFormula) : NandFormula := .nand (.invert a) (.invert b)

def NandFormula.trueValue : NandFormula := .nand (.wire (.input 0)) (.invert (.wire (.input 0)))

def NandFormula.sameBit (a b : Nat) : NandFormula :=
  let p := NandFormula.wire (.gate a)
  let q := NandFormula.wire (.gate b)
  (p.conj q).disj ((NandFormula.invert p).conj (.invert q))

def NandFormula.sameWires (left right : List Nat) : NandFormula :=
  if left.length == right.length then
    (left.zip right).foldr (fun (a, b) formula => (sameBit a b).conj formula) trueValue
  else .invert trueValue

def expandGate : BooleanGate → NandFormula
  | .input i => .wire (.input i)
  | .const true => NandFormula.trueValue
  | .const false => .invert NandFormula.trueValue
  | .not i => .invert (.wire (.gate i))
  | .and i j => (NandFormula.wire (.gate i)).conj (.wire (.gate j))
  | .or i j => (NandFormula.wire (.gate i)).disj (.wire (.gate j))
  | .equal left right => NandFormula.sameWires left right
  | .select c a b =>
    let condition := NandFormula.wire (.gate c)
    (condition.conj (.wire (.gate a))).disj ((NandFormula.invert condition).conj (.wire (.gate b)))

@[simp] theorem NandFormula.eval_conj (read : Wire → Bool) (a b : NandFormula) :
    (a.conj b).eval read = (a.eval read && b.eval read) := by simp [conj, eval]

@[simp] theorem NandFormula.eval_disj (read : Wire → Bool) (a b : NandFormula) :
    (a.disj b).eval read = (a.eval read || b.eval read) := by simp [disj, eval, Bool.not_and]

@[simp] theorem NandFormula.eval_trueValue (read : Wire → Bool) : trueValue.eval read = true := by
  simp [trueValue, eval]

@[simp] theorem NandFormula.eval_sameBit (read : Wire → Bool) (a b : Nat) :
    (sameBit a b).eval read = (read (.gate a) == read (.gate b)) := by
  cases ra : read (.gate a) <;> cases rb : read (.gate b) <;> simp [sameBit, eval, ra, rb]

private theorem eval_sameWires (read : Wire → Bool) (left right : List Nat) :
    (NandFormula.sameWires left right).eval read =
      ((left.map fun i => read (.gate i)) == (right.map fun i => read (.gate i))) := by
  by_cases same : left.length = right.length
  · simp only [NandFormula.sameWires, same, beq_self_eq_true, ↓reduceIte]
    induction left generalizing right with
    | nil =>
      have empty : right = [] := List.length_eq_zero_iff.mp same.symm
      subst right
      simp
    | cons a rest ih =>
      cases right with
      | nil => simp at same
      | cons b tail =>
        have restSame : rest.length = tail.length := Nat.succ.inj same
        simp [ih tail restSame]
  · have distinct : (left.map fun i => read (.gate i)) ≠ (right.map fun i => read (.gate i)) := by
      intro eq
      exact same (by simpa using congrArg List.length eq)
    simp [NandFormula.sameWires, NandFormula.eval, same, distinct]

theorem expandGate_correct (gate : BooleanGate) (inputs values : Bits) :
    (expandGate gate).eval (Wire.read inputs values) = gate.eval inputs values := by
  cases gate with
  | input i => rfl
  | const b => cases b <;> simp [expandGate, BooleanGate.eval, NandFormula.eval]
  | not i => rfl
  | and i j => simp [expandGate, BooleanGate.eval, Wire.read, NandFormula.eval]
  | or i j => simp [expandGate, BooleanGate.eval, Wire.read, NandFormula.eval]
  | equal left right => exact eval_sameWires (Wire.read inputs values) left right
  | select c a b =>
    cases h : values[c]?.getD false <;> simp [expandGate, BooleanGate.eval, Wire.read, NandFormula.eval, h]

end TFNP.BooleanCircuit
