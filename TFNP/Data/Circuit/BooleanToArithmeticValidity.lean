import TFNP.Data.Circuit.BooleanToArithmetic

/-! # Wire bounds for the arithmetic translation of Boolean gates -/

namespace TFNP.BooleanArithmetic

open RationalCircuit

private theorem wire_before (slots : List Unit) (i j : Nat) (earlier : j < i) :
    originalWire slots j < 1+blockWidth slots*i := by
  have bound := Nat.mul_le_mul_left (blockWidth slots) earlier
  simpa only [originalWire,Nat.add_comm 1] using Nat.lt_succ_of_le bound

private theorem bitLiteral_valid (b : Bool) : (bitLiteral b).valid = true := by
  cases b <;> decide +kernel

private theorem blanks_valid (ports base count : Nat) :
    validGates ports base (List.replicate count (.constant Rational.zero)) = true := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
    simp only [List.replicate_succ,validGates,Gate.ready,ih,Bool.and_true]
    decide +kernel

private theorem comparison_valid (ports start a b previous : Nat)
    (pos : 0 < start) (ha : a < start) (hb : b < start) (hp : previous < start) :
    validGates ports start (bitComparison start a b previous) = true := by
  simp only [validGates,bitComparison,Gate.ready,Bool.and_eq_true,Bool.and_true,decide_eq_true_eq]
  omega

private theorem comparisonBody_valid (slots : List Unit) (ports i : Nat) (left right : List Nat)
    (hleft : left.all (· < i) = true) (hright : right.all (· < i) = true) :
    validGates ports (1+blockWidth slots*i) (comparisonBody slots (1+blockWidth slots*i) left right) = true := by
  let base := 1+blockWidth slots*i
  have readPrevious (xs : List Nat) (valid : xs.all (· < i) = true) (k : Nat) :
      (xs[k]?.map (originalWire slots)).getD 0 < base := by
    cases h : xs[k]? with
    | none => change 0 < base; dsimp only [base]; omega
    | some j =>
      have early : j < i := of_decide_eq_true (List.all_eq_true.mp valid j (List.mem_of_getElem? h))
      rw [Option.map_some,Option.getD_some]
      exact wire_before slots i j early
  unfold comparisonBody
  rw [List.range_eq_range']
  have length (k : Nat) : (comparisonPair slots base left right k).length = 5 := rfl
  have blockValid (k : Nat) : validGates ports (base+5*k) (comparisonPair slots base left right k) = true := by
    unfold comparisonPair
    apply comparison_valid
    · dsimp only [base]; omega
    · exact (readPrevious left hleft k).trans_le (Nat.le_add_right ..)
    · exact (readPrevious right hright k).trans_le (Nat.le_add_right ..)
    · split <;> (dsimp only [base]; omega)
  simpa only [Nat.mul_zero,Nat.add_zero] using
    validGates_rangeBlocks (ports := ports) (base := base) (first := 0) (count := slots.length)
      length (fun k _ => blockValid k)

theorem block_valid (slots : List Unit) (ports i : Nat) (g : BooleanGate)
    (ready : g.ready ports i = true) : validGates ports (1+blockWidth slots*i) (block slots i g) = true := by
  let base := 1+blockWidth slots*i
  have earlier (j : Nat) (bound : j < i) : originalWire slots j < base := wire_before slots i j bound
  cases g with
  | input port =>
    simpa only [block,validGates_append,blanks_valid,Bool.true_and,validGates,Gate.ready,Bool.and_true,
      BooleanGate.ready] using ready
  | const value =>
    simp only [block,validGates_append,blanks_valid,validGates,Gate.ready,Bool.and_true,bitLiteral_valid]
  | not j =>
    have hj := earlier j (of_decide_eq_true ready)
    simp only [block,validGates_append,blanks_valid,Bool.true_and,validGates,Gate.ready,Bool.and_true,
      List.length_replicate,Bool.and_eq_true,decide_eq_true_eq]
    dsimp only [base] at hj
    omega
  | and j k | or j k =>
    simp only [BooleanGate.ready,Bool.and_eq_true,decide_eq_true_eq] at ready
    have hj := earlier j ready.1
    have hk := earlier k ready.2
    simp only [block,validGates_append,blanks_valid,Bool.true_and,validGates,Gate.ready,Bool.and_true,
      List.length_replicate,Bool.and_eq_true,decide_eq_true_eq]
    dsimp only [base] at hj hk
    omega
  | select condition yes no =>
    simp only [BooleanGate.ready,Bool.and_eq_true,decide_eq_true_eq] at ready
    have c := earlier condition ready.1.1
    have y := earlier yes ready.1.2
    have n := earlier no ready.2
    simp only [block,validGates_append,blanks_valid,Bool.true_and,validGates,Gate.ready,Bool.and_true,
      List.length_replicate,Bool.and_eq_true,decide_eq_true_eq]
    dsimp only [base] at c y n
    omega
  | equal left right =>
    simp only [BooleanGate.ready,Bool.and_eq_true] at ready
    have body := comparisonBody_valid slots ports i left right ready.1 ready.2
    have literal : Rational.zero.valid = true := by decide +kernel
    by_cases len : (left.length == right.length) = true
    · have earlier : (if slots.isEmpty then 0 else 1+blockWidth slots*i+5*slots.length-1) <
          1+blockWidth slots*i+5*slots.length+3 := by split <;> omega
      have bounds := decide_eq_true_iff.mpr earlier
      simp only [block,ite_eq_left len,validGates_append,body,Bool.true_and,comparisonBody_length,
        validGates,Gate.ready,literal,Bool.and_true]
      change (decide (_ < _) && decide (_ < _)) = true
      rw [Bool.and_eq_true_iff]
      exact ⟨bounds,bounds⟩
    · simp only [block,ite_eq_right len,validGates_append,body,validGates,Gate.ready,literal,Bool.and_true]

theorem ready_at (c : BooleanCircuit) (valid : c.valid = true) (i : Nat) (hi : i < c.gates.length) :
    c.gates[i].ready c.inputWidth i = true := by
  have all (gates : List BooleanGate) (first : Nat) (h : BooleanCircuit.validGates c.inputWidth first gates = true)
      (j : Nat) (hj : j < gates.length) : gates[j].ready c.inputWidth (first+j) = true := by
    induction gates generalizing first j with
    | nil => simp at hj
    | cons gate rest ih =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      cases j with
      | zero => simpa only [List.getElem_cons_zero,Nat.add_zero] using head
      | succ j =>
        simpa only [List.getElem_cons_succ,Nat.add_succ,Nat.succ_add] using
          ih (first+1) tail j (Nat.lt_of_succ_lt_succ hj)
  simpa only [Nat.zero_add] using all c.gates 0 (Bool.and_eq_true_iff.mp valid).1 i hi

theorem arithmeticCircuit_valid (c : BooleanCircuit) (valid : c.valid = true) : (arithmeticCircuit c).valid = true := by
  let slots := comparisonSlots c.gates
  let blocks := fun i => block slots i (c.gates[i]?.getD (.const false))
  have count (indices : List Nat) : (indices.flatMap blocks).length = blockWidth slots * indices.length := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,show (blocks i).length = _ from block_length ..,
        ih,Nat.mul_succ,Nat.add_comm]
  have zero : Rational.one.valid = true := by decide +kernel
  have outValid := (Bool.and_eq_true_iff.mp valid).2
  change (validGates c.inputs.length 0 (.constant Rational.one :: (List.range c.gates.length).flatMap blocks) &&
    (c.outputs.map (originalWire slots)).all (fun i => i < (.constant Rational.one :: (List.range c.gates.length).flatMap blocks).length)) = true
  simp only [validGates,Gate.ready,zero,Bool.true_and,Bool.and_eq_true]
  constructor
  · rw [List.range_eq_range']
    have width (i : Nat) : (blocks i).length = blockWidth slots := block_length ..
    have correct (i : Nat) (mem : i ∈ List.range' 0 c.gates.length) :
        validGates c.inputs.length (1+blockWidth slots*i) (blocks i) = true := by
      rw [← List.range_eq_range'] at mem
      have hi := List.mem_range.mp mem
      exact block_valid slots c.inputs.length i _ (by
        simpa only [List.getElem?_eq_getElem hi,Option.getD_some,BooleanCircuit.inputWidth] using ready_at c valid i hi)
    simpa only [Nat.mul_zero,Nat.add_zero] using validGates_rangeBlocks (base := 1) (first := 0) width correct
  · apply List.all_eq_true.mpr
    intro wire member
    obtain ⟨i,output,rfl⟩ := List.mem_map.mp member
    have bound : i < c.gates.length := of_decide_eq_true (List.all_eq_true.mp outValid i output)
    apply decide_eq_true_iff.mpr
    rw [List.length_cons,count,List.length_range]
    have fit := wire_before slots c.gates.length i bound
    omega

end TFNP.BooleanArithmetic
