import TFNP.Problems.LinearFixpoint
import TFNP.Reductions.LinearFixpointToEndOfLine.Region

/-!
# Exact witnesses from a feasible circuit region

The region's affine gate equations determine the arithmetic trace. Its
clamp equations then give an exact fixed point, which the problem verifier
accepts when its trace and point fit the specified witness cutoff.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt

private theorem same_evaluated_wires (c : Circuit) (valid : c.valid = true) (ports a b : Nat → Rat)
    (left : Evaluated ports a 0 c.gates) (right : Evaluated ports b 0 c.gates) :
    ∀ i < c.gates.length, a i = b i := by
  simp only [Circuit.valid, Bool.and_eq_true] at valid
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have ready := validGates_ready_at c.inputs.length 0 c.gates valid.1 hi
    have h₁ := left i hi
    have h₂ := right i hi
    simp only [Nat.zero_add] at ready h₁ h₂
    rw [h₁, h₂]
    cases gate : c.gates[i] <;> try rfl
    all_goals
      rename_i j k
      have within : j < i ∧ k < i := by
        simpa only [gate, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
      simp only [Gate.eval, ih j within.1 (within.1.trans hi), ih k within.2 (within.2.trans hi)]

theorem linearBlock_of_check (c : Circuit) (good : c.gates.all (linearGate c.gates) = true) :
    LinearBlock 0 c.gates := by
  have stored (i : Nat) (literal : isLiteral c.gates i = true) : LiteralAt 0 c.gates i := by
    unfold isLiteral at literal
    split at literal
    · rename_i q eq
      exact ⟨q, Nat.zero_le _, by simpa only [Nat.sub_zero] using eq⟩
    · cases literal
  intro a b member
  have both := List.all_eq_true.mp good _ member
  simp only [linearGate, Bool.or_eq_true] at both
  exact both.imp (stored a) (stored b)

theorem trace_eq_of_region (c : Circuit) (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (point wireValues : List Rational) (width : point.length = c.inputs.length)
    (traceWidth : wireValues.length = c.gates.length)
    (pointValid : point.all Rational.valid = true) (traceValid : wireValues.all Rational.valid = true)
    (branches : Nat → Bool)
    (satisfies : RegionSatisfies c.gates branches (fun i => (read point i).toRat)
      (fun i => (read wireValues i).toRat)) :
    wireValues = c.evaluate point := by
  have values := same_evaluated_wires c valid _ _ _ (satisfies.evaluated linear)
    (c.evaluated point valid width.symm pointValid)
  apply List.ext_getElem
  · simp only [Circuit.evaluate, evaluateGates_length, traceWidth]
  · intro i ht he
    have h := values i (traceWidth ▸ ht)
    have atTrace := Rational.fields_of_valid (wireValues[i]) (List.all_eq_true.mp traceValid _ (List.getElem_mem ht))
    have evaluated := c.evaluated_read_valid point i
    rw [RationalCircuit.read, List.getElem?_eq_getElem he, Option.getD_some] at evaluated
    have atEvaluation := Rational.fields_of_valid ((c.evaluate point)[i]) evaluated
    simp only [RationalCircuit.read, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem he, Option.getD_some] at h
    have num := atTrace.1.symm.trans ((congrArg Rat.num h).trans atEvaluation.1)
    have den := atTrace.2.symm.trans ((congrArg Rat.den h).trans atEvaluation.2)
    have extensionality (a b : Rational) (hn : a.numerator = b.numerator)
        (hd : a.denominator = b.denominator) : a = b := by
      cases a
      cases b
      exact congrArg₂ Rational.mk hn hd
    exact extensionality _ _ num den

/-- If all regional inequalities and exact fixed point equations hold, then
the computed arithmetic trace gives a solution of the checked problem. -/
theorem exactWitness_of_region (x : Instance) (valid : x.valid = true) (point : List Rational)
    (width : point.length = x.circuit.inputs.length) (unit : point.all inUnit = true)
    (values : Nat → Rat) (branches : Nat → Bool) (clamps : Nat → ClampBranch)
    (gates : RegionSatisfies x.circuit.gates branches (fun i => (read point i).toRat) values)
    (outputs : ∀ i (hi : i < x.circuit.outputs.length),
      let w := x.circuit.outputs[i]
      (clamps i).Holds (values w) ∧
        (read point i).toRat = ((clamps i).form w).eval (fun j => (read point j).toRat) values)
    (bound : (Answer.fixedPoint point (x.circuit.evaluate point)).encodedLength ≤ x.cutoff) :
    IsSolution x (.fixedPoint point (x.circuit.evaluate point)) := by
  let c := x.circuit
  have syntaxOk := valid
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at syntaxOk
  have circuitOk : c.valid = true := by
    have check := syntaxOk.1.1
    simp only [Circuit.checkWeights, Bool.and_eq_true] at check
    exact check.1.1
  have pointOk : point.all Rational.valid = true := by
    apply List.all_eq_true.mpr
    intro q hq
    exact ((inUnit_iff q).mp (List.all_eq_true.mp unit q hq)).1
  have actual := c.evaluated point circuitOk width.symm pointOk
  have candidate := gates.evaluated (linearBlock_of_check c syntaxOk.2)
  have same := same_evaluated_wires c circuitOk _ _ _ candidate actual
  have circuitWires := circuitOk
  simp only [Circuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at circuitWires
  have fixed : isFixed c point (c.evaluate point) = true := by
    rw [isFixed, List.all_eq_true]
    intro i hi
    have atInput := List.mem_range.mp hi
    have atOutput : i < c.outputs.length := (width.trans syntaxOk.1.2).symm ▸ atInput
    let w := c.outputs[i]
    let r := read (c.evaluate point) w
    have den := ((Rational.valid_iff r).mp (c.evaluated_read_valid point w)).1
    have pd : 0 < (read point i).denominator := by
      have v := List.all_eq_true.mp pointOk point[i] (List.getElem_mem atInput)
      simpa only [RationalCircuit.read, List.getElem?_eq_getElem atInput, Option.getD_some] using
        ((Rational.valid_iff _).mp v).1
    have od := ((Rational.valid_iff _).mp (clamp_valid (c.evaluated_read_valid point w))).1
    have inside : w < c.gates.length := circuitWires.2 w (List.getElem_mem atOutput)
    have row := outputs i atOutput
    simp only [onOutput, List.getElem?_eq_getElem atOutput, Option.getD_some]
    change equalRaw (read point i) (clamp r) = true
    apply (equalRaw_iff pd od).mpr
    rw [row.2, ClampBranch.form_eval _ _ _ _ row.1, same w inside, clamp_eq den]
  simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨valid, width⟩, unit⟩, checkTrace_evaluate c point circuitOk width.symm pointOk⟩, fixed⟩, bound⟩

end TFNP.LinearFixpoint
