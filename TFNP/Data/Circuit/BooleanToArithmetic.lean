import TFNP.Data.Circuit.Boolean
import TFNP.Data.Circuit.BooleanArithmetic
import TFNP.Data.Circuit.RationalTrace.Blocks

/-!
# Replace Boolean gates by blocks of arithmetic gates

Each original wire has one fixed address in the translated circuit. The
blocks have a common width large enough for any list comparison in the
input. Comparisons fold conjunction over the corresponding bit pairs.
-/

namespace TFNP.BooleanArithmetic

open RationalCircuit

def comparisonSlots (gates : List BooleanGate) : List Unit :=
  gates.flatMap fun g => match g with
    | .equal left _ => left.map fun _ => ()
    | _ => []

def blockWidth (slots : List Unit) : Nat := 5*slots.length+4

def originalWire (slots : List Unit) (i : Nat) : Nat := blockWidth slots * (i+1)

def bitLiteral (value : Bool) : Rational := if value then Rational.one else Rational.zero

def bitComparison (start left right previous : Nat) : List Gate :=
  [.max left right,.min left right,.sub start (start+1),.sub 0 (start+2),.min previous (start+3)]

def comparisonPair (slots : List Unit) (base : Nat) (left right : List Nat) (index : Nat) : List Gate :=
  let start := base+5*index
  let a := (left[index]?.map (originalWire slots)).getD 0
  let b := (right[index]?.map (originalWire slots)).getD 0
  let previous := if index == 0 then 0 else start-1
  bitComparison start a b previous

def comparisonBody (slots : List Unit) (base : Nat) (left right : List Nat) : List Gate :=
  (List.range slots.length).flatMap (comparisonPair slots base left right)

def block (slots : List Unit) (index : Nat) (gate : BooleanGate) : List Gate :=
  let base := 1+blockWidth slots*index
  let selectBase := base+5*slots.length
  let wire := originalWire slots
  let blank := Gate.constant Rational.zero
  match gate with
  | .equal left right =>
    let previous := if slots.isEmpty then 0 else selectBase-1
    let result := if left.length == right.length then .min previous previous else blank
    comparisonBody slots base left right ++ [blank,blank,blank,result]
  | .select condition yes no =>
    List.replicate (5*slots.length) blank ++
      [.sub 0 (wire condition),.min (wire condition) (wire yes),.min selectBase (wire no),
       .max (selectBase+1) (selectBase+2)]
  | .input i => List.replicate (5*slots.length+3) blank ++ [.input i]
  | .const value => List.replicate (5*slots.length+3) blank ++ [.constant (bitLiteral value)]
  | .not i => List.replicate (5*slots.length+3) blank ++ [.sub 0 (wire i)]
  | .and i j => List.replicate (5*slots.length+3) blank ++ [.min (wire i) (wire j)]
  | .or i j => List.replicate (5*slots.length+3) blank ++ [.max (wire i) (wire j)]

def arithmeticCircuit (c : BooleanCircuit) : Circuit :=
  let slots := comparisonSlots c.gates
  ⟨c.inputs,.constant Rational.one :: (List.range c.gates.length).flatMap (fun i => block slots i (c.gates[i]?.getD (.const false))),
    c.outputs.map (originalWire slots)⟩

theorem comparisonSlots_fits (gates : List BooleanGate) (left right : List Nat) (h : .equal left right ∈ gates) :
    left.length ≤ (comparisonSlots gates).length := by
  induction gates with
  | nil => simp at h
  | cons gate gates ih =>
    rcases List.mem_cons.mp h with rfl | later
    · simp [comparisonSlots]
    · simp only [comparisonSlots,List.flatMap_cons,List.length_append]
      exact (ih later).trans (Nat.le_add_left ..)

theorem comparisonBody_length (slots : List Unit) (base : Nat) (left right : List Nat) :
    (comparisonBody slots base left right).length = 5*slots.length := by
  have count (indices : List Nat) :
      (indices.flatMap (comparisonPair slots base left right)).length = 5*indices.length := by
    induction indices with
    | nil => rfl
    | cons i tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,comparisonPair,bitComparison,ih]
      omega
  simpa only [comparisonBody,List.length_range] using count (List.range slots.length)

theorem block_length (slots : List Unit) (i : Nat) (gate : BooleanGate) :
    (block slots i gate).length = blockWidth slots := by
  cases gate <;> simp only [block,blockWidth,comparisonBody_length,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]

end TFNP.BooleanArithmetic
