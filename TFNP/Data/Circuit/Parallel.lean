import TFNP.Data.Circuit.Wiring

/-!
# Parallel circuit evaluation

Combine two circuits that read the same input. The output lists of the two
circuits are concatenated in order.
-/

namespace TFNP.BooleanCircuit

def parallel (left right : BooleanCircuit) : BooleanCircuit :=
  let input := identityFor left.inputs
  let first := input.plug left
  let second := (first.withOutputs input.outputs).plug right
  second.withOutputs (first.outputs ++ second.outputs)

@[simp] theorem parallel_inputWidth (left right : BooleanCircuit) :
    (left.parallel right).inputWidth = left.inputWidth := rfl

@[simp] theorem parallel_outputWidth (left right : BooleanCircuit) :
    (left.parallel right).outputWidth = left.outputWidth + right.outputWidth := by
  simp [parallel, withOutputs, plug, outputWidth]

theorem parallel_correct (left right : BooleanCircuit) (v : Bits) (lv : left.valid = true)
    (rv : right.valid = true) (same : left.inputWidth = right.inputWidth)
    (width : v.length = left.inputWidth) :
    (left.parallel right).valid = true ∧
      (left.parallel right).eval v = left.eval v ++ right.eval v := by
  let input := identityFor left.inputs
  let first := input.plug left
  let saved := first.withOutputs input.outputs
  let second := saved.plug right
  have iv : input.valid = true := identityFor_valid _
  have iw : input.outputWidth = left.inputWidth := by
    simp [input, identityFor, outputWidth, inputWidth]
  have fv : first.valid = true := valid_plug _ _ iv lv iw
  have oldToFirst : input.gates.length ≤ first.gates.length := by simp [first, plug]
  have firstToSecond : first.gates.length ≤ second.gates.length := by simp [second, saved, plug, withOutputs]
  have inputPins (i : Nat) (h : i ∈ input.outputs) : i < first.gates.length :=
    (pins_bounded _ iv i h).trans_le oldToFirst
  have savedValid : saved.valid = true := withOutputs_valid _ _ fv inputPins
  have savedWidth : saved.outputWidth = right.inputWidth := iw.trans same
  have sv : second.valid = true := valid_plug _ _ savedValid rv savedWidth
  have readFirst (pins : List Nat) (bounded : ∀ i ∈ pins, i < input.gates.length) :
      pins.map (readWire (first.wires v)) = pins.map (readWire (input.wires v)) :=
    read_before_plug input left v pins bounded
  have keptInput : saved.eval v = v := by
    change input.outputs.map (readWire (first.wires v)) = v
    rw [readFirst _ (pins_bounded _ iv)]
    exact identityFor_eval _ _ width
  have leftEval : first.eval v = left.eval v := by
    rw [show first = input.plug left from rfl, eval_plug _ _ _ iv lv iw, identityFor_eval _ _ width]
  have rightEval : second.eval v = right.eval v := by
    rw [show second = saved.plug right from rfl, eval_plug _ _ _ savedValid rv savedWidth, keptInput]
  have firstRead : first.outputs.map (readWire (second.wires v)) = first.eval v :=
    read_before_plug saved right v first.outputs (pins_bounded _ fv)
  constructor
  · apply withOutputs_valid _ _ sv
    intro i hi
    rcases List.mem_append.mp hi with inFirst | inSecond
    · exact (pins_bounded _ fv i inFirst).trans_le firstToSecond
    · exact pins_bounded _ sv i inSecond
  · change (first.outputs ++ second.outputs).map (readWire (second.wires v)) = _
    rw [List.map_append, firstRead, leftEval]
    change left.eval v ++ second.eval v = _
    rw [rightEval]

/-- Prove well-formedness without choosing an input vector. -/
theorem parallel_valid (left right : BooleanCircuit) (lv : left.valid = true)
    (rv : right.valid = true) (same : left.inputWidth = right.inputWidth) :
    (left.parallel right).valid = true :=
  (parallel_correct left right left.zero lv rv same left.zero_length).1

end TFNP.BooleanCircuit
