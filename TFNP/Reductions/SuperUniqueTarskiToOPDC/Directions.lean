import TFNP.Problems.SuperUniqueTarski
import TFNP.Data.Circuit.Comparison
import TFNP.Data.Circuit.ParallelDirect
import TFNP.Data.Circuit.WireProjection

/-! # The comparison circuits for the reduction to OPDC -/

namespace TFNP.SuperUniqueTarskiToOPDC

open PTime.Encoding BooleanCircuit
open SuperUniqueTarski (Instance coordinate)

private def slot (width axis : Nat) (values : List α) : List α :=
  (values.drop (axis * width)).take width

private theorem slot_length {width axis n : Nat} {values : List α}
    (len : values.length = n * width) (axisFits : axis < n) :
    (slot width axis values).length = width := by
  have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt axisFits)
  rw [Nat.succ_mul, ← len] at h
  simp only [slot, List.length_take, List.length_drop]
  omega

theorem valid_spec {x : Instance} (valid : x.valid = true) :
    x.circuit.valid = true ∧ x.circuit.outputWidth = x.circuit.inputWidth ∧
      x.circuit.inputWidth = x.bounds.length * x.grid.slotWidth := by
  simp only [Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at valid
  exact ⟨valid.1.1, valid.1.2.symm, valid.2⟩

private def axisDirections (x : Instance) (axis : Nat) : BooleanCircuit :=
  let width := x.grid.slotWidth
  let input := wireProjection (x.circuit.inputs, slot width axis (List.range x.circuit.inputWidth))
  let output := x.circuit.withOutputs (slot width axis x.circuit.outputs)
  (output.compareOutputs input).parallel (input.compareOutputs output)

private theorem axisDirections_spec (x : Instance) (p : Bits) (valid : x.valid = true)
    (length : p.length = x.circuit.inputWidth) (axis : Nat) (axisFits : axis < x.bounds.length) :
    (axisDirections x axis).valid = true ∧
    (axisDirections x axis).inputWidth = x.circuit.inputWidth ∧
    (axisDirections x axis).eval p =
      [decide (coordinate x (x.circuit.eval p) axis < coordinate x p axis),
       decide (coordinate x p axis < coordinate x (x.circuit.eval p) axis)] := by
  obtain ⟨ready, square, packed⟩ := valid_spec valid
  let width := x.grid.slotWidth
  let inputPins := slot width axis (List.range x.circuit.inputWidth)
  let outputPins := slot width axis x.circuit.outputs
  let input := wireProjection (x.circuit.inputs, inputPins)
  let output := x.circuit.withOutputs outputPins
  have inputReady : input.valid = true := by
    apply wireProjection_valid
    intro i hi
    exact List.mem_range.mp (List.mem_of_mem_drop (List.mem_of_mem_take hi))
  have outputReady : output.valid = true := by
    apply withOutputs_valid _ _ ready
    intro i hi
    exact pins_bounded _ ready i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
  have inputEval : input.eval p = slot width axis p := by
    rw [wireProjection_eval _ _ _ length]
    simp only [inputPins, slot, List.map_take, List.map_drop]
    rw [← length, readRange]
  have outputEval : output.eval p = slot width axis (x.circuit.eval p) := by
    simp only [output, outputPins, slot, BooleanCircuit.withOutputs, BooleanCircuit.eval,
      List.map_take, List.map_drop]
  have widths : input.outputWidth = output.outputWidth := by
    change inputPins.length = outputPins.length
    exact (slot_length (by simpa using packed) axisFits).trans
      (slot_length (square.trans packed) axisFits).symm
  obtain ⟨downValid, down⟩ :=
    compareOutputs_correct output input p outputReady inputReady rfl length widths.symm
  obtain ⟨upValid, up⟩ :=
    compareOutputs_correct input output p inputReady outputReady rfl length widths
  obtain ⟨bothValid, both⟩ :=
    parallel_correct (output.compareOutputs input) (input.compareOutputs output) p
      downValid upValid rfl length
  refine ⟨bothValid, rfl, ?_⟩
  change ((output.compareOutputs input).parallel (input.compareOutputs output)).eval p = _
  rw [both, down, up, inputEval, outputEval]
  rfl

def axisDirectionCircuit (input : Instance × Nat) : BooleanCircuit :=
  axisDirections input.1 input.2

ptime_encoding axisDirectionInput : Instance × Nat
ptime_compile axisDirectionCircuit

private def directionCircuit (x : Instance) : BooleanCircuit :=
  parallelDirect (x.circuit.inputs, (List.range x.bounds.length).map (fun i => axisDirectionCircuit (x, i)))

def build (x : Instance) : OPDC.Instance :=
  if x.valid then ⟨x.bounds, directionCircuit x⟩ else ⟨[], ⟨[], [], [0]⟩⟩

private def comparisons (x : Instance) (p : Bits) (i : Nat) : Bits :=
  [decide (coordinate x (x.circuit.eval p) i < coordinate x p i),
   decide (coordinate x p i < coordinate x (x.circuit.eval p) i)]

private theorem directionCircuit_spec (x : Instance) (valid : x.valid = true) (p : Bits)
    (length : p.length = x.circuit.inputWidth) :
    (directionCircuit x).valid = true ∧
      (directionCircuit x).inputWidth = x.circuit.inputWidth ∧
      (directionCircuit x).eval p = (List.range x.bounds.length).flatMap (comparisons x p) := by
  obtain ⟨ready, width, evaluate⟩ := parallelDirect_correct x.circuit.inputs
    ((List.range x.bounds.length).map (fun i => axisDirectionCircuit (x, i))) p length (by
      intro c present
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp present
      have spec := axisDirections_spec x p valid length i (List.mem_range.mp hi)
      exact ⟨spec.1, spec.2.1⟩)
  refine ⟨ready, width, ?_⟩
  rw [directionCircuit, evaluate, List.flatMap_map]
  apply List.flatMap_congr
  intro i hi
  exact (axisDirections_spec x p valid length i (List.mem_range.mp hi)).2.2

theorem build_valid (x : Instance) : (build x).valid = x.valid := by
  cases valid : x.valid with
  | false => simp [build, valid, OPDC.Instance.valid, BooleanCircuit.valid, validGates, outputWidth]
  | true =>
    have spec := directionCircuit_spec x valid x.circuit.zero x.circuit.zero_length
    have count := congrArg List.length spec.2.2
    simp only [eval_length, List.length_flatMap, comparisons, List.length_cons,
      List.length_nil, List.map_const', List.length_range, List.sum_replicate_nat] at count
    have size := (valid_spec valid).2.2
    simp [build, valid, OPDC.Instance.valid, spec.1, spec.2.1, count, size, Instance.grid,
      OPDC.Instance.slotWidth, Nat.mul_comm]

private theorem flatMap_pairs_get (l : List α) (f : α → Bool) (g : α → Bool) (i : Nat)
    (hi : i < l.length) :
    ((l.flatMap fun a => [f a, g a])[2 * i]?.getD false = f l[i]) ∧
      ((l.flatMap fun a => [f a, g a])[2 * i + 1]?.getD false = g l[i]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simpa only [Nat.mul_succ, List.flatMap_cons, List.cons_append, List.nil_append,
        List.getElem?_cons_succ, List.getElem_cons_succ] using
        ih i (Nat.lt_of_succ_lt_succ hi)

theorem directionAt_build (x : Instance) (valid : x.valid = true) (p : Bits)
    (length : p.length = x.circuit.inputWidth) (i : Nat) (hi : i < x.bounds.length) :
    OPDC.directionAt ((build x).directions.eval p) i =
      if coordinate x (x.circuit.eval p) i < coordinate x p i then .down
      else if coordinate x p i < coordinate x (x.circuit.eval p) i then .up else .stay := by
  rw [show (build x).directions = directionCircuit x by simp [build, valid],
    (directionCircuit_spec x valid p length).2.2]
  have h := flatMap_pairs_get (List.range x.bounds.length)
    (fun j => decide (coordinate x (x.circuit.eval p) j < coordinate x p j))
    (fun j => decide (coordinate x p j < coordinate x (x.circuit.eval p) j))
    i (by simpa using hi)
  simp only [List.getElem_range] at h
  unfold OPDC.directionAt comparisons
  rw [h.1, h.2]
  dsimp only
  generalize coordinate x (x.circuit.eval p) i = target
  generalize coordinate x p i = source
  split <;> split <;> simp_all
  omega

end TFNP.SuperUniqueTarskiToOPDC
