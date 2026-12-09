import TFNP.Data.Circuit.Builder

/-!
# Parallel gates on a fixed prefix

A block whose gates read only already available wires can evaluate all
its gates against the same prefix. This applies to banks of tape-cell
updates and to the read masks used by machine simulation.
-/

namespace TFNP.BooleanCircuit

theorem gate_ready_mono (gate : BooleanGate) (ports low high : Nat) (le : low ≤ high)
    (ready : gate.ready ports low = true) : gate.ready ports high = true := by
  cases gate <;>
    simp only [BooleanGate.ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ready ⊢
  all_goals
    first
    | exact ready
    | exact ready.trans_le le
    | exact ⟨ready.1.trans_le le, ready.2.trans_le le⟩
    | exact ⟨⟨ready.1.1.trans_le le, ready.1.2.trans_le le⟩, ready.2.trans_le le⟩
    | exact ⟨fun wire mem => (ready.1 wire mem).trans_le le, fun wire mem => (ready.2 wire mem).trans_le le⟩

theorem gate_eval_append_prefix (gate : BooleanGate) (inputs seen suffix : Bits)
    (ready : gate.ready inputs.length seen.length = true) :
    gate.eval inputs (seen ++ suffix) = gate.eval inputs seen := by
  cases gate with
  | input _ | const _ => rfl
  | not wire =>
    change Bool.not (readWire (seen++suffix) wire) = Bool.not (readWire seen wire)
    rw [readWire_append_lt _ _ _ (by simpa only [BooleanGate.ready,decide_eq_true_eq] using ready)]
  | and a b | or a b =>
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    simp only [BooleanGate.eval, List.getElem?_append_left ready.1, List.getElem?_append_left ready.2]
  | equal a b =>
    simp only [BooleanGate.ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ready
    change (a.map (readWire (seen++suffix)) == b.map (readWire (seen++suffix))) =
      (a.map (readWire seen) == b.map (readWire seen))
    rw [readWire_map_append_lt _ _ _ ready.1, readWire_map_append_lt _ _ _ ready.2]
  | select condition yes no =>
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
    simp only [BooleanGate.eval, List.getElem?_append_left ready.1.1,
      List.getElem?_append_left ready.1.2, List.getElem?_append_left ready.2]

theorem evalGates_staticBlock (inputs prefixWires added : Bits) (gates : List BooleanGate)
    (ready : ∀ gate ∈ gates, gate.ready inputs.length prefixWires.length = true) :
    evalGates inputs (prefixWires ++ added) gates =
      prefixWires ++ (added ++ gates.map (fun gate => gate.eval inputs prefixWires)) := by
  induction gates generalizing added with
  | nil => simp [evalGates]
  | cons gate rest ih =>
    have head := ready gate (List.mem_cons_self ..)
    have tail (g : BooleanGate) (present : g ∈ rest) : g.ready inputs.length prefixWires.length = true :=
      ready g (List.mem_cons_of_mem _ present)
    simp only [evalGates, List.map_cons, gate_eval_append_prefix _ _ _ _ head, List.append_assoc]
    rw [ih _ tail, List.append_assoc]
    rfl

theorem validGates_staticBlock (ports position : Nat) (gates : List BooleanGate)
    (ready : ∀ gate ∈ gates, gate.ready ports position = true) :
    validGates ports position gates = true := by
  induction gates generalizing position with
  | nil => rfl
  | cons gate rest ih =>
    simp only [validGates, Bool.and_eq_true]
    exact ⟨ready gate (List.mem_cons_self ..), ih (position+1) (fun g present =>
      gate_ready_mono g ports position (position+1) (Nat.le_succ _) (ready g (List.mem_cons_of_mem _ present)))⟩

end TFNP.BooleanCircuit
