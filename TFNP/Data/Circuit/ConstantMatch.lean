import TFNP.Data.Circuit.Parallel
import TFNP.Data.Circuit.Wiring

/-!
# Matching a fixed Boolean input

Compare the input ports with a fixed key. A transition table can place
one copy of this circuit per row to identify the active row.
-/

namespace TFNP.BooleanCircuit

def constantFor (ports : List Unit) (values : Bits) : BooleanCircuit :=
  ⟨ports, values.map .const, List.range values.length⟩

theorem evalGates_constants (input seen values : Bits) :
    evalGates input seen (values.map BooleanGate.const) = seen ++ values := by
  induction values generalizing seen with
  | nil => simp [evalGates]
  | cons head rest ih =>
    simp only [List.map_cons, evalGates, BooleanGate.eval, ih]
    rw [List.append_assoc]
    rfl

theorem validGates_constants (width pos : Nat) (values : Bits) :
    validGates width pos (values.map BooleanGate.const) = true := by
  induction values generalizing pos with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons, validGates, BooleanGate.ready, ih, Bool.and_self]

@[simp] theorem constantFor_valid (ports : List Unit) (values : Bits) : (constantFor ports values).valid = true := by
  simp only [constantFor, valid, validGates_constants, List.length_map, Bool.true_and, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  exact fun _ h => h

@[simp] theorem constantFor_eval (ports : List Unit) (values input : Bits) :
    (constantFor ports values).eval input = values := by
  change (List.range values.length).map (readWire (evalGates input [] (values.map BooleanGate.const))) = _
  rw [evalGates_constants, List.nil_append, readRange]

def constantMatcher (input : List Unit × Bits) : BooleanCircuit :=
  let (ports,key) := input
  let base := (identityFor ports).parallel (constantFor ports key)
  let left := base.outputs.take ports.length
  let right := base.outputs.drop ports.length
  (base.emit (.equal left right)).withOutputs [base.gates.length]

private theorem matchBase_valid (ports : List Unit) (key : Bits) :
    ((identityFor ports).parallel (constantFor ports key)).valid = true :=
  parallel_valid _ _ (identityFor_valid ports) (constantFor_valid ports key) rfl

private theorem matchBase_ready (ports : List Unit) (key : Bits) :
    let base := (identityFor ports).parallel (constantFor ports key)
    (BooleanGate.equal (base.outputs.take ports.length) (base.outputs.drop ports.length)).ready
      base.inputWidth base.gates.length = true := by
  let base := (identityFor ports).parallel (constantFor ports key)
  have h := pins_bounded base (matchBase_valid ports key)
  simp only [BooleanGate.ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun i member => h i (List.mem_of_mem_take member), fun i member => h i (List.mem_of_mem_drop member)⟩

theorem constantMatcher_valid (ports : List Unit) (key : Bits) : (constantMatcher (ports,key)).valid = true := by
  let base := (identityFor ports).parallel (constantFor ports key)
  let gate := BooleanGate.equal (base.outputs.take ports.length) (base.outputs.drop ports.length)
  have ready := matchBase_ready ports key
  apply withOutputs_valid _ _ (emit_valid base gate (matchBase_valid ports key) ready)
  intro wire member
  have atLast : wire = base.gates.length := List.mem_singleton.mp member
  rw [atLast]
  change base.gates.length < (base.gates ++ [gate]).length
  simp

theorem constantMatcher_eval (ports : List Unit) (key input : Bits) (width : input.length = ports.length) :
    (constantMatcher (ports,key)).eval input = [input == key] := by
  let base := (identityFor ports).parallel (constantFor ports key)
  let left := base.outputs.take ports.length
  let right := base.outputs.drop ports.length
  let gate := BooleanGate.equal left right
  have all : base.eval input = input ++ key := by
    exact (parallel_correct _ _ _ (identityFor_valid ports) (constantFor_valid ports key) rfl width).2.trans
      (congrArg₂ (· ++ ·) (identityFor_eval _ _ width) (constantFor_eval _ _ _))
  have lhs : left.map (readWire (base.wires input)) = input := by
    change (base.outputs.take ports.length).map (readWire (base.wires input)) = input
    rw [List.map_take, show base.outputs.map (readWire (base.wires input)) = base.eval input from rfl,
      all, ← width, List.take_left]
  have rhs : right.map (readWire (base.wires input)) = key := by
    change (base.outputs.drop ports.length).map (readWire (base.wires input)) = key
    rw [List.map_drop, show base.outputs.map (readWire (base.wires input)) = base.eval input from rfl,
      all, ← width, List.drop_left]
  change [readWire ((base.emit gate).wires input) base.gates.length] = _
  rw [read_emit_last]
  change [left.map (readWire (base.wires input)) == right.map (readWire (base.wires input))] = _
  rw [lhs, rhs]

ptime_compile constantMatcher

end TFNP.BooleanCircuit
