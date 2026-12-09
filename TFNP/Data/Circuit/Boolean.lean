import TFNP.Core.Composition
import PTime.Compile
import PTime.TM.Raw.List

/-!
# Multi-output Boolean circuits

Inputs and outputs have explicit port lists. Gates refer to earlier gates by
their zero-based positions in the gate list. Evaluation is total on Lean data,
and the well-formedness check rejects invalid wire references. The equality
gate names both wire lists explicitly. It represents a linear number of
ordinary Boolean gates. A select gate is a three-input multiplexer.
-/

namespace TFNP

open PTime.Encoding

inductive BooleanGate where
  | input (port : Nat)
  | const (value : Bool)
  | not (wire : Nat)
  | and (left right : Nat)
  | or (left right : Nat)
  | equal (left right : List Nat)
  | select (condition yes no : Nat)
  deriving DecidableEq, Repr, BinaryEncoding

structure BooleanCircuit where
  inputs : List Unit
  gates : List BooleanGate
  outputs : List Nat
  deriving DecidableEq, Repr, BinaryEncoding

ptime_encoding vertexEncoding : Bits
ptime_encoding unitPortsEncoding : List Unit
ptime_encoding booleanGatesEncoding : List BooleanGate
ptime_encoding outputPortsEncoding : List Nat

theorem encodeNat_zero : encodeNat 0 = [false] := by simp [encodeNat, digits, frame]
theorem encodeNat_one : encodeNat 1 = [true, true, false] := by simp [encodeNat, digits, frame]
theorem encodeNat_two : encodeNat 2 = [true, true, true, false, false] := by
  simp [encodeNat, digits, frame]

namespace BooleanGate

def ready (ports position : Nat) : BooleanGate → Bool
  | .input port => port < ports
  | .const _ => true
  | .not wire => wire < position
  | .and left right | .or left right => left < position && right < position
  | .equal left right => left.all (fun wire => wire < position) &&
      right.all (fun wire => wire < position)
  | .select condition yes no => condition < position && yes < position && no < position

def eval (ports wires : Bits) : BooleanGate → Bool
  | .input i => ports[i]?.getD false
  | .const b => b
  | .not i => !(wires[i]?.getD false)
  | .and i j => wires[i]?.getD false && wires[j]?.getD false
  | .or i j => wires[i]?.getD false || wires[j]?.getD false
  | .equal left right =>
      (left.map (fun i => wires[i]?.getD false)) == (right.map (fun i => wires[i]?.getD false))
  | .select condition yes no =>
      if wires[condition]?.getD false then wires[yes]?.getD false else wires[no]?.getD false

end BooleanGate

namespace BooleanCircuit

def inputWidth (c : BooleanCircuit) : Nat := c.inputs.length

def outputWidth (c : BooleanCircuit) : Nat := c.outputs.length

def validGates (ports position : Nat) : List BooleanGate → Bool
  | [] => true
  | gate :: rest => gate.ready ports position && validGates ports (position + 1) rest

def valid (c : BooleanCircuit) : Bool :=
  validGates c.inputWidth 0 c.gates && c.outputs.all (fun wire => wire < c.gates.length)

def validSelfMap (c : BooleanCircuit) : Bool :=
  c.valid && c.inputWidth == c.outputWidth

def evalGates (inputs : Bits) (values : Bits) : List BooleanGate → Bits
  | [] => values
  | gate :: rest => evalGates inputs (values ++ [gate.eval inputs values]) rest

def eval (c : BooleanCircuit) (inputs : Bits) : Bits :=
  let values := evalGates inputs [] c.gates
  c.outputs.map fun i => values[i]?.getD false

@[simp] theorem eval_length (c : BooleanCircuit) (input : Bits) :
    (c.eval input).length = c.outputWidth := by
  simp [eval, outputWidth]

def zero (c : BooleanCircuit) : Bits := c.inputs.map (fun _ => false)

@[simp] theorem zero_length (c : BooleanCircuit) : c.zero.length = c.inputWidth := by
  simp [zero, inputWidth]

theorem encodeUnitList_length (ports : List Unit) :
    (encodeList encodeUnit ports).length = 4 * ports.length + 1 := by
  induction ports with
  | nil => simp [encodeList, constructor, encodeNat, digits, frame]
  | cons head tail ih =>
      cases head
      simp only [encodeList, constructor, List.length_append, encodeUnit, List.length_cons,
        List.length_nil, ih]
      have tag : (encodeNat 1).length = 3 := by simp [encodeNat, digits, frame]
      rw [tag]
      omega

theorem unitList_encode (ports : List Unit) :
    BinaryEncoding.encode ports = encodeList encodeUnit ports := by
  induction ports with
  | nil => rfl
  | cons head tail ih =>
    change constructor 1 (encodeUnit head ++ (BinaryEncoding.encode tail ++ [])) = _
    rw [ih, List.append_nil]
    rfl

theorem inputWidth_le_size (c : BooleanCircuit) :
    c.inputWidth ≤ (BooleanCircuit.binaryEncoding.encode c).length := by
  rcases c with ⟨ports, gates, outputs⟩
  change ports.length ≤
    (constructor 0 (BinaryEncoding.encode ports ++
      (BinaryEncoding.encode gates ++ (BinaryEncoding.encode outputs ++ [])))).length
  rw [unitList_encode]
  simp only [constructor, List.length_append, encodeUnitList_length]
  omega

theorem vertex_encode (v : Bits) : vertexEncoding.encode v = encodeList encodeBool v := by
  induction v with
  | nil => rfl
  | cons b rest ih =>
    change constructor 1 (encodeBool b ++ (vertexEncoding.encode rest ++ [])) = _
    rw [ih, List.append_nil]
    rfl

theorem vertex_size (v : Bits) :
    (vertexEncoding.encode v).length = 4 * v.length + 1 := by
  rw [vertex_encode, PTime.TM.Raw.encodeBoolList_eq]
  induction v with
  | nil => rfl
  | cons b v ih =>
      simp only [List.nil_append, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

end BooleanCircuit

end TFNP
