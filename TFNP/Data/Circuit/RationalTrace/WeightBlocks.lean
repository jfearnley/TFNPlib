import TFNP.Data.Circuit.RationalTrace.Weight
import TFNP.Data.Circuit.RationalTrace.Plug

/-! # Bound multiplication weights through locally assembled gate blocks -/

namespace TFNP.RationalCircuit

def Weighted (weights : Nat → Nat) (fresh : Nat) (gates : List Gate) : Prop :=
  ∀ i (hi : i < gates.length), weights (fresh+i) = gates[i].weight weights

theorem Circuit.weighted (c : Circuit) (valid : c.valid = true) :
    Weighted (readWeight (evaluateWeights [] c.gates)) 0 c.gates := by
  intro i hi
  rw [Nat.zero_add]
  exact c.evaluatedWeight valid hi

theorem Weighted.append {weights : Nat → Nat} {fresh : Nat} {before after : List Gate}
    (h : Weighted weights fresh (before++after)) :
    Weighted weights fresh before ∧ Weighted weights (fresh+before.length) after := by
  constructor
  · intro i hi
    have early : i < (before++after).length := by simp only [List.length_append]; omega
    simpa only [List.getElem_append_left hi] using h i early
  · intro i hi
    have late : before.length+i < (before++after).length := by simp only [List.length_append]; omega
    have step := h (before.length+i) late
    rw [List.getElem_append_right (Nat.le_add_right ..)] at step
    simpa only [Nat.add_assoc,Nat.add_sub_cancel_left] using step

theorem Weighted.rangeBlocks {weights : Nat → Nat} {base stride first count : Nat}
    {blocks : Nat → List Gate} (length : ∀ i, (blocks i).length = stride)
    (h : Weighted weights (base+stride*first) ((List.range' first count).flatMap blocks)) :
    ∀ i ∈ List.range' first count, Weighted weights (base+stride*i) (blocks i) := by
  induction count generalizing first with
  | zero => simp
  | succ count ih =>
    rw [List.range'_succ,List.flatMap_cons] at h
    obtain ⟨head,tail⟩ := h.append
    intro i inside
    rcases List.mem_cons.mp inside with rfl | after
    · exact head
    · rw [length,Nat.add_assoc,← Nat.mul_succ] at tail
      exact ih tail i after

def NonMultiplying (gates : List Gate) : Prop :=
  ∀ a b, Gate.mul a b ∉ gates

theorem NonMultiplying.append {before after : List Gate}
    (a : NonMultiplying before) (b : NonMultiplying after) : NonMultiplying (before++after) := by
  intro i j h
  rcases List.mem_append.mp h with left | right
  · exact a i j left
  · exact b i j right

theorem Weighted.nonMultiplying_bound {weights : Nat → Nat} {fresh ports : Nat} {gates : List Gate}
    (valid : validGates ports fresh gates = true) (steps : Weighted weights fresh gates)
    (affine : NonMultiplying gates) (cap : Nat) (capPos : 1 ≤ cap) (earlierWeights : ∀ i < fresh, weights i ≤ cap) :
    ∀ i < gates.length, weights (fresh+i) ≤ cap := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have ready := validGates_ready_at ports fresh gates valid hi
    have prior (j : Nat) (early : j < fresh+i) : weights j ≤ cap := by
      rcases lt_or_ge j fresh with outside | within
      · exact earlierWeights j outside
      · have slot : j-fresh < i := by omega
        simpa only [Nat.add_sub_of_le within] using ih (j-fresh) slot (slot.trans hi)
    rw [steps i hi]
    cases h : gates[i] with
    | input _ | constant _ => exact capPos
    | mul a b =>
      exact False.elim (affine a b (h ▸ List.getElem_mem hi))
    | add a b | sub a b | min a b | max a b =>
      simp only [h,Gate.ready,Bool.and_eq_true_iff,decide_eq_true_eq] at ready
      exact max_le (prior a ready.1) (prior b ready.2)

theorem Weighted.onWires_bound {weights : Nat → Nat} {base : Nat} {pins : List Nat} {gates : List Gate}
    (steps : Weighted weights base (gates.map (Gate.onWires base pins)))
    (valid : validGates pins.length 0 gates = true) (affine : NonMultiplying gates)
    (cap : Nat) (capPos : 1 ≤ cap) (input : ∀ i ∈ pins, weights i ≤ cap) :
    ∀ i < gates.length, weights (base+i) ≤ cap := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have ready := validGates_ready_at pins.length 0 gates valid hi
    have equation := steps i (by simpa only [List.length_map] using hi)
    rw [List.getElem_map] at equation
    rw [equation]
    cases h : gates[i] with
    | input j =>
      have bound : j < pins.length := by simpa only [h,Gate.ready,decide_eq_true_eq] using ready
      simp only [Gate.onWires,Gate.weight,max_self,pluggedInput,List.getElem?_eq_getElem bound,Option.getD_some]
      exact input pins[j] (List.getElem_mem bound)
    | constant _ => exact capPos
    | mul a b => exact False.elim (affine a b (h ▸ List.getElem_mem hi))
    | add a b | sub a b | min a b | max a b =>
      simp only [h,Gate.ready,Bool.and_eq_true_iff,decide_eq_true_eq,Nat.zero_add] at ready
      exact max_le (ih a ready.1 (ready.1.trans hi)) (ih b ready.2 (ready.2.trans hi))

end TFNP.RationalCircuit
