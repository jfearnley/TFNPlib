import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnMesh
import TFNP.Reductions.LinearFixpointToEndOfLine.SolveDenseRegion
import TFNP.Reductions.LinearFixpointToEndOfLine.ConstraintBounds
import TFNP.Reductions.LinearFixpointToEndOfLine.Witness

/-!
# Recovering a circuit point and trace from a small residual

Build the region selected by the sample trace, solve its dense rows,
and split the resulting coordinates back into ports and gate wires.
The selected region supplies the exact fixed-point equations.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt LinearSystem

def recoverCircuitRegion (c : Circuit) (sample : List Rational) : List Rational :=
  let trace := c.evaluate sample
  solveDenseRegion (computeDenseConstraints (c,trace)) (sample ++ trace) (CircuitRegionBounds.fieldWidth c)

def recoverCircuitPoint (c : Circuit) (sample : List Rational) : List Rational :=
  (recoverCircuitRegion c sample).take c.inputs.length

def recoverCircuitTrace (c : Circuit) (sample : List Rational) : List Rational :=
  (recoverCircuitRegion c sample).drop c.inputs.length

private theorem values_read_range (qs : List Rational) :
    (List.range qs.length).map (fun i => (RationalCircuit.read qs i).toRat) = qs.map Rational.toRat := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have h : i < qs.length := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, RationalCircuit.read, List.getElem?_eq_getElem h,
      Option.getD_some]

private theorem columnValues (c : Circuit) (point trace : List Rational)
    (arity : point.length = c.inputs.length) (wires : trace.length = c.gates.length) :
    (variableColumns c).map (Variable.value (fun j => (read point j).toRat) (fun j => (read trace j).toRat)) =
      (point ++ trace).map Rational.toRat := by
  rw [List.map_append, variableColumns, List.map_append, List.map_map, List.map_map, ← arity, ← wires]
  exact congrArg₂ (· ++ ·) (values_read_range point) (values_read_range trace)

theorem recoverCircuitRegion_length (c : Circuit) (sample : List Rational)
    (width : sample.length = c.inputs.length) :
    (recoverCircuitRegion c sample).length = CircuitRegionBounds.columns c := by
  simp [recoverCircuitRegion, CircuitRegionBounds.columns, width, Circuit.evaluate]

theorem recoverCircuitPoint_length (c : Circuit) (sample : List Rational)
    (width : sample.length = c.inputs.length) :
    (recoverCircuitPoint c sample).length = c.inputs.length := by
  simp [recoverCircuitPoint, recoverCircuitRegion_length c sample width, CircuitRegionBounds.columns]

theorem recoverCircuitTrace_length (c : Circuit) (sample : List Rational)
    (width : sample.length = c.inputs.length) :
    (recoverCircuitTrace c sample).length = c.gates.length := by
  simp [recoverCircuitTrace, recoverCircuitRegion_length c sample width, CircuitRegionBounds.columns]

theorem recoverCircuitRegion_valid (c : Circuit) (sample : List Rational)
    (sampleValid : sample.all Rational.valid = true) :
    ∀ q ∈ recoverCircuitRegion c sample, q.valid = true := by
  apply solveIntegerRegion_valid
  intro q present
  rcases List.mem_append.mp present with atInput | atWire
  · exact List.all_eq_true.mp sampleValid q atInput
  · obtain ⟨i, whereRead⟩ := List.getElem?_of_mem atWire
    simpa only [RationalCircuit.read, whereRead, Option.getD_some] using c.evaluated_read_valid sample i

theorem recoverCircuitRegion_holds (c : Circuit) (sample : List Rational) (width : sample.length = c.inputs.length)
    (square : c.inputs.length = c.outputs.length) (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (unit : sample.all inUnit = true)
    (residual : ∀ i < c.outputs.length,
      |(onOutput c (c.evaluate sample) i).toRat - (read sample i).toRat| ≤
        rationalSampleTolerance (computeConstraints (c,c.evaluate sample)).length (CircuitRegionBounds.columns c)
          (CircuitRegionBounds.fieldWidth c)) :
    ∀ row ∈ computeConstraints (c,c.evaluate sample),
      row.Holds (fun j => (read (recoverCircuitPoint c sample) j).toRat)
        (fun j => (read (recoverCircuitTrace c sample) j).toRat) := by
  let trace := c.evaluate sample
  let both := sample ++ trace
  let dense := computeDenseConstraints (c,trace)
  let fieldWidth := CircuitRegionBounds.fieldWidth c
  let tol := rationalSampleTolerance (computeConstraints (c,trace)).length (CircuitRegionBounds.columns c) fieldWidth
  have traceLen : trace.length = c.gates.length := by simp [trace, Circuit.evaluate]
  have len : both.length = CircuitRegionBounds.columns c := by
    simp only [both, List.length_append, width, traceLen, CircuitRegionBounds.columns]
  have denseLen : dense.length = (computeConstraints (c,trace)).length := List.length_map _
  have canonical (i : Nat) : (read trace i).valid = true := c.evaluated_read_valid sample i
  have bothValid : ∀ q ∈ both, q.valid = true := by
    intro q h
    rcases List.mem_append.mp h with fromPoint | fromTrace
    · exact ((inUnit_iff _).mp (List.all_eq_true.mp unit q fromPoint)).1
    · obtain ⟨i,whereRead⟩ := List.getElem?_of_mem fromTrace
      simpa only [RationalCircuit.read, whereRead, Option.getD_some] using canonical i
  have fits (row : DenseConstraint) (member : row ∈ dense) :
      row.coefficients.length = both.length ∧
      (row.rhs.valid = true ∧ row.rhs.numerator.natAbs ≤ 2^fieldWidth ∧ row.rhs.denominator ≤ 2^fieldWidth) ∧
      ∀ q ∈ row.coefficients, q.valid = true ∧ q.numerator.natAbs ≤ 2^fieldWidth ∧ q.denominator ≤ 2^fieldWidth := by
    rw [len]
    exact computeDenseConstraints_bounded c trace valid square canonical row member
  have tolNonnegative : 0 ≤ tol := by
    unfold tol rationalSampleTolerance
    exact div_nonneg (sampleTolerance_pos ..).le (by positivity)
  have approxDense (row : DenseConstraint) (member : row ∈ dense) :
      row.Approximate (both.map Rational.toRat) (rationalSampleTolerance dense.length both.length fieldWidth) := by
    obtain ⟨sparse, fromCircuit, rfl⟩ := List.mem_map.mp member
    let p := fun j => (read sample j).toRat
    let v := fun j => (read trace j).toRat
    have approx := computeConstraints_sample c sample valid linear width unit tol tolNonnegative residual sparse fromCircuit
    have value := computeDenseConstraints_value c trace valid square canonical sparse fromCircuit p v
    rw [columnValues c sample trace width traceLen] at value
    change (sparse.dense (variableColumns c)).value (both.map Rational.toRat) = sparse.value p v at value
    cases relation : sparse.comparison
    all_goals
      simp only [Constraint.dense, relation] at value
      simp only [DenseConstraint.Approximate, Constraint.dense, relation, denseLen, len]
      rw [value]
      simpa only [Constraint.Approximate, relation] using approx
  have solved := solveDenseRegion_holds dense both fieldWidth bothValid fits approxDense
  let point := recoverCircuitPoint c sample
  let wires := recoverCircuitTrace c sample
  have splitEq : point ++ wires = recoverCircuitRegion c sample :=
    List.take_append_drop _ _
  intro row present
  have atDense : row.dense (variableColumns c) ∈ dense := List.mem_map.mpr ⟨row,present,rfl⟩
  have exactRow : (row.dense (variableColumns c)).Holds ((point++wires).map Rational.toRat) := by
    rw [splitEq]
    exact solved _ atDense
  have value := computeDenseConstraints_value c trace valid square canonical row present
    (fun j => (read point j).toRat) (fun j => (read wires j).toRat)
  rw [columnValues c point wires (recoverCircuitPoint_length c sample width) (recoverCircuitTrace_length c sample width)]
    at value
  cases relation : row.comparison
  all_goals
    simp only [Constraint.dense, relation] at value
    simp only [DenseConstraint.Holds, Constraint.dense, relation] at exactRow
    rw [value] at exactRow
    simpa only [Constraint.Holds, relation] using exactRow

def recoverCircuitAnswer (c : Circuit) (sample : List Rational) : Answer :=
  .fixedPoint (recoverCircuitPoint c sample) (recoverCircuitTrace c sample)

theorem recoverCircuitAnswer_semantics (x : Instance) (valid : x.valid = true)
    (sample : List Rational) (width : sample.length = x.circuit.inputs.length)
    (unit : sample.all inUnit = true)
    (residual : ∀ i < x.circuit.outputs.length,
      |(onOutput x.circuit (x.circuit.evaluate sample) i).toRat - (read sample i).toRat| ≤
        rationalSampleTolerance (computeConstraints (x.circuit,x.circuit.evaluate sample)).length
          (CircuitRegionBounds.columns x.circuit) (CircuitRegionBounds.fieldWidth x.circuit)) :
    (recoverCircuitPoint x.circuit sample).all inUnit = true ∧
      recoverCircuitTrace x.circuit sample = x.circuit.evaluate (recoverCircuitPoint x.circuit sample) ∧
      ((recoverCircuitAnswer x.circuit sample).encodedLength ≤ x.cutoff →
        IsSolution x (recoverCircuitAnswer x.circuit sample)) := by
  let c := x.circuit
  let sampleTrace := c.evaluate sample
  let point := recoverCircuitPoint c sample
  let wires := recoverCircuitTrace c sample
  have syntaxOk := valid
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at syntaxOk
  have circuitOk : c.valid = true := by
    have weights := syntaxOk.1.1
    simp only [Circuit.checkWeights, Bool.and_eq_true] at weights
    exact weights.1.1
  have linear := linearBlock_of_check c syntaxOk.2
  have holds := recoverCircuitRegion_holds c sample width syntaxOk.1.2 circuitOk linear unit residual
  obtain ⟨cube, gates, out⟩ := computeConstraints_sound c sampleTrace (c.evaluated_read_valid sample)
    (fun i => (read point i).toRat) (fun i => (read wires i).toRat) holds
  have sampleValid : sample.all Rational.valid = true := by
    apply List.all_eq_true.mpr
    intro q h
    exact ((inUnit_iff _).mp (List.all_eq_true.mp unit q h)).1
  have pointValid : point.all Rational.valid = true := by
    apply List.all_eq_true.mpr
    intro q h
    exact recoverCircuitRegion_valid c sample sampleValid q (List.mem_of_mem_take h)
  have wiresValid : wires.all Rational.valid = true := by
    apply List.all_eq_true.mpr
    intro q h
    exact recoverCircuitRegion_valid c sample sampleValid q (List.mem_of_mem_drop h)
  have pointWidth := recoverCircuitPoint_length c sample width
  have wireWidth := recoverCircuitTrace_length c sample width
  have recoveredInCube : point.all inUnit = true := by
    apply List.all_eq_true.mpr
    intro q present
    obtain ⟨i, atIndex, same⟩ := List.mem_iff_getElem.mp present
    have slot := cube i (pointWidth ▸ atIndex)
    rw [RationalCircuit.read, List.getElem?_eq_getElem atIndex, Option.getD_some, same] at slot
    exact (inUnit_iff q).mpr ⟨List.all_eq_true.mp pointValid q present, slot⟩
  have sameTrace := trace_eq_of_region c circuitOk linear point wires pointWidth wireWidth pointValid wiresValid _ gates
  refine ⟨recoveredInCube, sameTrace, fun bounded => ?_⟩
  change (Answer.fixedPoint point wires).encodedLength ≤ x.cutoff at bounded
  change IsSolution x (.fixedPoint point wires)
  rw [sameTrace] at bounded ⊢
  refine exactWitness_of_region x valid point pointWidth recoveredInCube
    (fun i => (read wires i).toRat) _
    (fun i => ClampBranch.fromTraceValue (read sampleTrace (c.outputs[i]?.getD 0))) gates ?_ bounded
  intro i hi
  have hiC : i < c.outputs.length := hi
  rw [List.getElem?_eq_getElem hiC, Option.getD_some]
  exact out i hiC

theorem recoverCircuitAnswer_correct (x : Instance) (valid : x.valid = true)
    (sample : List Rational) (width : sample.length = x.circuit.inputs.length)
    (unit : sample.all inUnit = true)
    (residual : ∀ i < x.circuit.outputs.length,
      |(onOutput x.circuit (x.circuit.evaluate sample) i).toRat - (read sample i).toRat| ≤
        rationalSampleTolerance (computeConstraints (x.circuit,x.circuit.evaluate sample)).length
          (CircuitRegionBounds.columns x.circuit) (CircuitRegionBounds.fieldWidth x.circuit))
    (bounded : (recoverCircuitAnswer x.circuit sample).encodedLength ≤ x.cutoff) :
    IsSolution x (recoverCircuitAnswer x.circuit sample) :=
  (recoverCircuitAnswer_semantics x valid sample width unit residual).2.2 bounded

end TFNP.LinearFixpoint
