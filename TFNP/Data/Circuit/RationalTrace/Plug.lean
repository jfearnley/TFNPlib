import TFNP.Data.Circuit.RationalTrace.Batch

/-! # Place an arithmetic circuit after a bank of input wires -/

namespace TFNP.RationalCircuit

def pluggedInput (pins : List Nat) (port : Nat) : Nat := pins[port]?.getD 0

def Gate.onWires (base : Nat) (pins : List Nat) : Gate → Gate
  | .input port => .min (pluggedInput pins port) (pluggedInput pins port)
  | .constant r => .constant r
  | .add a b => .add (base+a) (base+b)
  | .sub a b => .sub (base+a) (base+b)
  | .mul a b => .mul (base+a) (base+b)
  | .min a b => .min (base+a) (base+b)
  | .max a b => .max (base+a) (base+b)

def Circuit.gatesOn (c : Circuit) (base : Nat) (pins : List Nat) : List Gate :=
  c.gates.map (Gate.onWires base pins)

def Circuit.outputsOn (c : Circuit) (base : Nat) : List Nat :=
  c.outputs.map (base+·)

@[simp] theorem Circuit.gatesOn_length (c : Circuit) (base : Nat) (pins : List Nat) :
    (c.gatesOn base pins).length = c.gates.length := List.length_map ..

@[simp] theorem Circuit.outputsOn_length (c : Circuit) (base : Nat) :
    (c.outputsOn base).length = c.outputs.length := List.length_map ..

private theorem Gate.onWires_ready {ports base position : Nat} {pins : List Nat} {g : Gate}
    (available : ∀ i ∈ pins, i < base) (ready : g.ready pins.length position = true) :
    (g.onWires base pins).ready ports (base+position) = true := by
  cases g with
  | input i =>
    have port : i < pins.length := of_decide_eq_true ready
    have earlier : pluggedInput pins i < base+position := by
      unfold pluggedInput
      rw [List.getElem?_eq_getElem port,Option.getD_some]
      exact (available pins[i] (List.getElem_mem port)).trans_le (Nat.le_add_right ..)
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true earlier,decide_eq_true earlier⟩
  | constant _ => exact ready
  | add _ _ | sub _ _ | mul _ _ | min _ _ | max _ _ =>
    simpa only [Gate.onWires,Gate.ready,Bool.and_eq_true,decide_eq_true_eq,Nat.add_lt_add_iff_left] using ready

theorem validGates_onWires {gates : List Gate} {base : Nat} {pins : List Nat}
    (available : ∀ i ∈ pins, i < base) (ports position : Nat)
    (ready : validGates pins.length position gates = true) :
    validGates ports (base+position) (gates.map (Gate.onWires base pins)) = true := by
  induction gates generalizing position with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ready
    exact Bool.and_eq_true_iff.mpr ⟨Gate.onWires_ready available head,
      by simpa only [Nat.add_assoc] using ih (position+1) tail⟩

theorem Circuit.gatesOn_valid (c : Circuit) (valid : c.valid = true) (ports base : Nat) (pins : List Nat)
    (width : pins.length = c.inputs.length) (available : ∀ i ∈ pins, i < base) :
    validGates ports base (c.gatesOn base pins) = true := by
  have ready := (Bool.and_eq_true_iff.mp valid).1
  rw [← width] at ready
  simpa only [Nat.add_zero,Circuit.gatesOn] using validGates_onWires available ports 0 ready

theorem Circuit.outputsOn_bounded (c : Circuit) (valid : c.valid = true) (base : Nat) (pins : List Nat) :
    ∀ i ∈ c.outputsOn base, i < base+(c.gatesOn base pins).length := by
  intro i hi
  obtain ⟨source,present,rfl⟩ := List.mem_map.mp hi
  rw [c.gatesOn_length]
  exact Nat.add_lt_add_left (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 source present)) base

private theorem Gate.onWires_eval (g : Gate) (ports values : Nat → Rat) (base : Nat) (pins : List Nat) :
    (g.onWires base pins).eval ports values =
      g.eval (fun i => values (pluggedInput pins i)) (fun i => values (base+i)) := by
  cases g <;> simp only [Gate.onWires,Gate.eval,min_self]

theorem Evaluated.onWires {ports values : Nat → Rat} {base : Nat} {pins : List Nat} {gates : List Gate}
    (steps : Evaluated ports values base (gates.map (Gate.onWires base pins))) :
    Evaluated (fun i => values (pluggedInput pins i)) (fun i => values (base+i)) 0 gates := by
  intro i hi
  have step := steps i (by simpa only [List.length_map] using hi)
  simpa only [Nat.zero_add,List.getElem_map,Gate.onWires_eval] using step

theorem Evaluated.gatesOn {ports values : Nat → Rat} {base : Nat} {pins : List Nat} {c : Circuit}
    (steps : Evaluated ports values base (c.gatesOn base pins)) :
    Evaluated (fun i => values (pluggedInput pins i)) (fun i => values (base+i)) 0 c.gates :=
  steps.onWires

end TFNP.RationalCircuit
