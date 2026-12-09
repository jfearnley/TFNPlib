import TFNP.Data.Circuit.Builder

/-!
# Unrolling a Boolean circuit

Append copies of a fixed transition in execution order. Each layer
computes its wire offset from its index, and reads the preceding
layer's outputs. The wire layout uses a linear number of copies
and requires no traversal of an already-built circuit.
-/

namespace TFNP.BooleanCircuit

def repeatedOffset (base next : BooleanCircuit) (stage : Nat) : Nat :=
  base.gates.length + stage * next.gates.length

def repeatedPins (base next : BooleanCircuit) : Nat → List Nat
  | 0 => base.outputs
  | stage+1 => next.outputs.map (repeatedOffset base next stage + ·)

def repeatFrom (input : BooleanCircuit × BooleanCircuit × List Unit) : BooleanCircuit :=
  let (base, next, clock) := input
  ⟨base.inputs, base.gates ++ (List.range clock.length).flatMap
    (fun stage => inlineGates (repeatedOffset base next stage) (repeatedPins base next stage) next.gates),
    repeatedPins base next clock.length⟩

@[simp] theorem repeatFrom_inputWidth (base next : BooleanCircuit) (clock : List Unit) :
    (repeatFrom (base,next,clock)).inputWidth = base.inputWidth := rfl

theorem repeatedGates_length (base next : BooleanCircuit) (stages : List Nat) :
    (stages.flatMap (fun stage =>
      inlineGates (repeatedOffset base next stage) (repeatedPins base next stage) next.gates)).length =
    stages.length * next.gates.length := by
  induction stages with
  | nil => simp
  | cons stage rest ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [List.length_cons, inlineGates, List.length_map, Nat.add_mul, Nat.one_mul, Nat.add_comm]

@[simp] theorem repeatFrom_gates_length (base next : BooleanCircuit) (clock : List Unit) :
    (repeatFrom (base,next,clock)).gates.length = repeatedOffset base next clock.length := by
  unfold repeatFrom
  dsimp only
  rw [List.length_append, repeatedGates_length, List.length_range]
  rfl

@[simp] theorem repeatFrom_nil (base next : BooleanCircuit) : repeatFrom (base,next,[]) = base := by
  cases base
  simp [repeatFrom, repeatedPins]

theorem repeatFrom_snoc (base next : BooleanCircuit) (clock : List Unit) :
    repeatFrom (base,next,clock ++ [()]) = (repeatFrom (base,next,clock)).plug next := by
  have gates :
      (repeatFrom (base,next,clock ++ [()])).gates =
        ((repeatFrom (base,next,clock)).plug next).gates := by
    change base.gates ++ (List.range (clock ++ [()]).length).flatMap _ =
      (repeatFrom (base,next,clock)).gates ++ inlineGates (repeatFrom (base,next,clock)).gates.length
        (repeatFrom (base,next,clock)).outputs next.gates
    rw [repeatFrom_gates_length]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, repeatFrom]
  have outputs :
      (repeatFrom (base,next,clock ++ [()])).outputs =
        ((repeatFrom (base,next,clock)).plug next).outputs := by
    change repeatedPins base next (clock ++ [()]).length =
      next.outputs.map ((repeatFrom (base,next,clock)).gates.length + ·)
    rw [repeatFrom_gates_length]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, repeatedPins]
  exact congrArg₂ (BooleanCircuit.mk base.inputs) gates outputs

theorem repeatFrom_outputWidth (base next : BooleanCircuit) (clock : List Unit)
    (width : base.outputWidth = next.inputWidth) (self : next.inputWidth = next.outputWidth) :
    (repeatFrom (base,next,clock)).outputWidth = next.inputWidth := by
  cases clock with
  | nil => simpa only [repeatFrom_nil] using width
  | cons _ clock =>
    change (repeatedPins base next (clock.length+1)).length = _
    rw [repeatedPins, List.length_map]
    exact self.symm

theorem repeatFrom_valid (base next : BooleanCircuit) (clock : List Unit)
    (baseValid : base.valid = true) (nextValid : next.valid = true)
    (width : base.outputWidth = next.inputWidth) (self : next.inputWidth = next.outputWidth) :
    (repeatFrom (base,next,clock)).valid = true := by
  induction clock using List.reverseRecOn with
  | nil => simpa only [repeatFrom_nil]
  | append_singleton clock tick ih =>
    cases tick
    rw [repeatFrom_snoc]
    exact valid_plug _ _ ih nextValid (repeatFrom_outputWidth base next clock width self)

theorem eval_repeatFrom (base next : BooleanCircuit) (clock : List Unit) (input : Bits)
    (baseValid : base.valid = true) (nextValid : next.valid = true)
    (width : base.outputWidth = next.inputWidth) (self : next.inputWidth = next.outputWidth) :
    (repeatFrom (base,next,clock)).eval input = (next.eval)^[clock.length] (base.eval input) := by
  induction clock using List.reverseRecOn with
  | nil => simp only [repeatFrom_nil, List.length_nil, Function.iterate_zero, id_eq]
  | append_singleton clock tick ih =>
    cases tick
    rw [repeatFrom_snoc, eval_plug _ _ _ (repeatFrom_valid base next clock baseValid nextValid width self)
      nextValid (repeatFrom_outputWidth base next clock width self), ih]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Function.iterate_succ_apply']

ptime_compile repeatFrom

end TFNP.BooleanCircuit
