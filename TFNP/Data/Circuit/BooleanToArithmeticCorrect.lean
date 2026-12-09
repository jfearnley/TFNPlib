import TFNP.Data.Circuit.BooleanToArithmeticGate
import TFNP.Data.Circuit.Builder

/-! # Arithmetic outputs agree with Boolean circuit evaluation -/

namespace TFNP.BooleanArithmetic

open RationalCircuit

private theorem evalGates_at (input before : Bits) (gates : List BooleanGate) (i : Nat) (hi : i < gates.length) :
    let values := BooleanCircuit.evalGates input before gates
    values[before.length+i]? = some (gates[i].eval input (values.take (before.length+i))) := by
  induction gates generalizing before i with
  | nil => simp at hi
  | cons g tail ih =>
    rw [BooleanCircuit.evalGates]
    cases i with
    | zero =>
      obtain ⟨extra,eq⟩ := BooleanCircuit.evalGates_extends input (before ++ [g.eval input before]) tail
      simp only [eq,List.append_assoc,List.cons_append,List.nil_append,Nat.add_zero,List.getElem_cons_zero,
        List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,List.take_left]
    | succ i =>
      have late := ih (before ++ [g.eval input before]) i (Nat.lt_of_succ_lt_succ hi)
      simpa only [List.getElem_cons_succ,List.length_append,List.length_cons,List.length_nil,Nat.add_zero,
        Nat.succ_eq_add_one,Nat.add_right_comm before.length 1 i,Nat.add_assoc] using late

theorem arithmeticCircuit_evaluated (c : BooleanCircuit) (valid : c.valid = true)
    (input : Bits) (ports value : Nat → Rat) (steps : Evaluated ports value 0 (arithmeticCircuit c).gates)
    (portValues : ∀ j, ports j = bit (input[j]?.getD false)) :
    (arithmeticCircuit c).outputs.map value = (c.eval input).map bit := by
  let slots := comparisonSlots c.gates
  let blocks := fun i => block slots i (c.gates[i]?.getD (.const false))
  let bits := BooleanCircuit.evalGates input [] c.gates
  change Evaluated _ _ 0 ([.constant Rational.one] ++ (List.range c.gates.length).flatMap blocks) at steps
  obtain ⟨start,stages⟩ := steps.append
  change Evaluated _ _ 1 _ at stages
  have one : value 0 = 1 := start 0 (by decide)
  have step (i : Nat) (hi : i < c.gates.length) :
      Evaluated ports value (1+blockWidth slots*i) (block slots i c.gates[i]) := by
    have uniform (j : Nat) : (blocks j).length = blockWidth slots := block_length ..
    rw [List.range_eq_range'] at stages
    have seen := Evaluated.rangeBlocks uniform (base := 1) (first := 0)
      (by simpa only [Nat.mul_zero,Nat.add_zero] using stages) i
      (by rw [← List.range_eq_range']; exact List.mem_range.mpr hi)
    simpa only [blocks,List.getElem?_eq_getElem hi,Option.getD_some] using seen
  have wire (i : Nat) (hi : i < c.gates.length) : value (originalWire slots i) = bit (bits[i]?.getD false) := by
    induction i using Nat.strong_induction_on with
    | ind i prior =>
      have ready := ready_at c valid i hi
      have fit (left right : List Nat) (isEqual : c.gates[i] = .equal left right) : left.length ≤ slots.length := by
        exact comparisonSlots_fits c.gates left right (isEqual ▸ List.getElem_mem hi)
      have previous (j : Nat) (earlier : j < i) :
          value (originalWire slots j) = bit ((bits.take i)[j]?.getD false) := by
        rw [List.getElem?_take_of_lt earlier]
        exact prior j earlier (earlier.trans hi)
      have gate : bits[i]? = some (c.gates[i].eval input (bits.take i)) := by
        simpa only [bits,List.length_nil,Nat.zero_add] using evalGates_at input [] c.gates i hi
      rw [gate,Option.getD_some]
      exact block_correct slots i c.gates[i] input (bits.take i) c.inputWidth ready fit one portValues previous (step i hi)
  change (c.outputs.map (originalWire slots)).map value = (c.outputs.map fun i => bits[i]?.getD false).map bit
  simp only [List.map_map]
  apply List.map_congr_left
  intro i output
  exact wire i (c.pins_bounded valid i output)

theorem arithmeticCircuit_correct (c : BooleanCircuit) (valid : c.valid = true)
    (input : Bits) (ports : List Rational) (width : ports.length = c.inputWidth)
    (portValid : ports.all Rational.valid = true)
    (portValues : ∀ j, (read ports j).toRat = bit (input[j]?.getD false)) :
    ((arithmeticCircuit c).outputs.map fun j => (read ((arithmeticCircuit c).evaluate ports) j).toRat) =
      (c.eval input).map bit := by
  let circ := arithmeticCircuit c
  have steps := circ.evaluated ports (arithmeticCircuit_valid c valid) width.symm portValid
  exact arithmeticCircuit_evaluated c valid input _ _ steps portValues

end TFNP.BooleanArithmetic
