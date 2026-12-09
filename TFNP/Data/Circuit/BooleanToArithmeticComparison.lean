import TFNP.Data.Circuit.BooleanToArithmeticValidity

/-! # The arithmetic comparison block computes Boolean list equality -/

namespace TFNP.BooleanArithmetic

open RationalCircuit

private def lookupBit (value : Nat → Bool) (wires : List Nat) (i : Nat) : Bool :=
  (wires[i]?.map value).getD true

private theorem listAgreement (value : Nat → Bool) (left right : List Nat) (count : Nat)
    (length : left.length = right.length) (fits : left.length ≤ count) :
    ((List.range count).all fun i => lookupBit value left i == lookupBit value right i) =
      ((left.map value) == (right.map value)) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  constructor
  · intro tests
    apply List.ext_getElem
    · simpa only [List.length_map] using length
    · intro i hi hj
      have inLeft : i < left.length := by simpa only [List.length_map] using hi
      have inRight : i < right.length := by simpa only [List.length_map] using hj
      have eq := List.all_eq_true.mp tests i (List.mem_range.mpr (inLeft.trans_le fits))
      simpa only [beq_iff_eq,lookupBit,List.getElem_map,List.getElem?_eq_getElem inLeft,
        List.getElem?_eq_getElem inRight,Option.map_some,Option.getD_some] using eq
  · intro same
    apply List.all_eq_true.mpr
    intro i _
    apply beq_iff_eq.mpr
    have atIndex := congrArg (fun l : List Bool => l[i]?.getD true) same
    simpa only [lookupBit,List.getElem?_map] using atIndex

private theorem bitComparison_correct {ports values : Nat → Rat} (start left right previous : Nat)
    (one : values 0 = 1) (steps : Evaluated ports values start (bitComparison start left right previous)) :
    values (start+4) = min (values previous) (agreement (values left) (values right)) := by
  have high : values start = max (values left) (values right) := by
    exact steps 0 (by change 0 < 5; decide)
  have low : values (start+1) = min (values left) (values right) := steps 1 (by change 1 < 5; decide)
  have diff : values (start+2) = values start-values (start+1) := steps 2 (by change 2 < 5; decide)
  have equal : values (start+3) = values 0-values (start+2) := steps 3 (by change 3 < 5; decide)
  have result : values (start+4) = min (values previous) (values (start+3)) := steps 4 (by change 4 < 5; decide)
  rw [result,equal,diff,high,low,one]
  rfl

def comparisonOutput (base count : Nat) : Nat := if count = 0 then 0 else base+5*count-1

theorem comparisonOutput_isEmpty (base : Nat) (slots : List Unit) :
    comparisonOutput base slots.length = (if slots.isEmpty then 0 else base+5*slots.length-1) := by
  cases slots <;> simp [comparisonOutput]

private theorem comparisonBody_correct {ports values : Nat → Rat} (slots : List Unit) (base : Nat)
    (left right : List Nat) (value : Nat → Bool) (one : values 0 = 1)
    (leftKnown : ∀ j ∈ left, values (originalWire slots j) = bit (value j))
    (rightKnown : ∀ j ∈ right, values (originalWire slots j) = bit (value j))
    (steps : Evaluated ports values base (comparisonBody slots base left right))
    (count : Nat) (fits : count ≤ slots.length) :
    values (comparisonOutput base count) =
      bit ((List.range count).all fun k => lookupBit value left k == lookupBit value right k) := by
  have read (wires : List Nat) (known : ∀ j ∈ wires, values (originalWire slots j) = bit (value j)) (k : Nat) :
      values ((wires[k]?.map (originalWire slots)).getD 0) = bit (lookupBit value wires k) := by
    unfold lookupBit
    cases h : wires[k]? with
    | none => exact one
    | some j => exact known j (List.mem_of_getElem? h)
  unfold comparisonBody at steps
  rw [List.range_eq_range'] at steps
  have blocks : ∀ k ∈ List.range' 0 slots.length,
      Evaluated ports values (base+5*k) (comparisonPair slots base left right k) := by
    have length (k : Nat) : (comparisonPair slots base left right k).length = 5 := rfl
    exact Evaluated.rangeBlocks length (by simpa only [Nat.mul_zero,Nat.add_zero] using steps)
  induction count with
  | zero => exact one
  | succ count ih =>
    have inside : count < slots.length := fits
    have member : count ∈ List.range' 0 slots.length := by
      rw [← List.range_eq_range']
      exact List.mem_range.mpr inside
    have curr := blocks count member
    unfold comparisonPair at curr
    have output : comparisonOutput base (count+1) = base+5*count+4 := by
      simp only [comparisonOutput,Nat.add_one,Nat.succ_ne_zero,↓reduceIte,Nat.mul_succ]
      omega
    have previous : (if (count == 0) = true then 0 else base+5*count-1) = comparisonOutput base count := by
      simp only [beq_iff_eq,comparisonOutput]
    rw [output, bitComparison_correct _ _ _ _ one curr,previous,ih (Nat.le_of_lt inside),
      read left leftKnown,read right rightKnown,agreement_bit,min_bit,List.range_succ,List.all_append,List.all_cons,
      List.all_nil,Bool.and_true]

theorem comparisonBody_result {ports values : Nat → Rat} (slots : List Unit) (base : Nat)
    (left right : List Nat) (value : Nat → Bool) (one : values 0 = 1)
    (leftKnown : ∀ j ∈ left, values (originalWire slots j) = bit (value j))
    (rightKnown : ∀ j ∈ right, values (originalWire slots j) = bit (value j))
    (steps : Evaluated ports values base (comparisonBody slots base left right))
    (length : left.length = right.length) (fits : left.length ≤ slots.length) :
    values (comparisonOutput base slots.length) = bit ((left.map value) == (right.map value)) := by
  rw [comparisonBody_correct slots base left right value one leftKnown rightKnown steps _ (Nat.le_refl _),
    listAgreement value left right _ length fits]

end TFNP.BooleanArithmetic
