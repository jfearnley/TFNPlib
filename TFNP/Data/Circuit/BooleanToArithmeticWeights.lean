import TFNP.Data.Circuit.BooleanToArithmetic
import TFNP.Data.Circuit.RationalTrace.WeightBlocks

/-! # Boolean circuit translation does not multiply wires -/

namespace TFNP.BooleanArithmetic

open RationalCircuit

private theorem block_nonMultiplying (slots : List Unit) (i : Nat) (gate : BooleanGate) :
    NonMultiplying (block slots i gate) := by
  intro a b present
  cases gate with
  | equal left right =>
    simp only [block,List.mem_append] at present
    rcases present with body | result
    · obtain ⟨k,_,atPair⟩ := List.mem_flatMap.mp body
      simp [comparisonPair,bitComparison] at atPair
    · simp only [List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,false_or] at result
      split at result <;> contradiction
  | input _ | const _ | not _ | and _ _ | or _ _ | select _ _ _ =>
    simp [block,List.mem_append,List.mem_replicate] at present

theorem arithmeticCircuit_nonMultiplying (c : BooleanCircuit) :
    NonMultiplying (arithmeticCircuit c).gates := by
  intro a b present
  simp only [arithmeticCircuit,List.mem_cons,reduceCtorEq,false_or] at present
  obtain ⟨i,_,member⟩ := List.mem_flatMap.mp present
  exact block_nonMultiplying _ _ _ a b member

end TFNP.BooleanArithmetic
