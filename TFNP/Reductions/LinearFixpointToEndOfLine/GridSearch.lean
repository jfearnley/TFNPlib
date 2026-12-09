import TFNP.Problems.EndOfLine
import TFNP.Reductions.LinearFixpointToEndOfLine.CircuitRecoverySize
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnGridBits

/-!
# Grid search and answer recovery for LinearFixpoint

A nonzero-dimensional instance uses the oriented grid with the
all-zero wire source. At a grid endpoint the recovery map samples a
vertex, solves its selected region, and returns a bounded exact answer.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt LinearSystem

def gridWireWidth (c : Circuit) : Nat := (2*c.inputs.length+1)*gridSlotWidth c

def gridTransition (c : Circuit) (wires : Bits) (outgoing : Bool) : Bits :=
  if positive : 0 < c.inputs.length then
    Kuhn.stepGridBits (gridColorFamily c positive) (gridSide_positive c positive) (gridSlotWidth c) wires outgoing
  else wires

theorem gridTransition_length (c : Circuit) (wires : Bits) (outgoing : Bool) :
    (gridTransition c wires outgoing).length = wires.length := by
  unfold gridTransition
  split
  · exact Kuhn.stepGridBits_length ..
  · rfl

theorem gridTransition_source (c : Circuit) (dimension : 0 < c.inputs.length) :
    let zero := List.replicate (gridWireWidth c) false
    gridTransition c zero false = zero ∧ gridTransition c zero true ≠ zero := by
  simp only [gridTransition, dite_eq_left dimension]
  exact Kuhn.stepGridBits_start (gridColorFamily c dimension) (gridSide_positive c dimension)
    (gridSlotWidth c) (gridSlot_dimension_fits c) (gridSlot_side_fits c) dimension

theorem gridTransition_source_back (c : Circuit) (dimension : 0 < c.inputs.length) :
    let zero := List.replicate (gridWireWidth c) false
    gridTransition c (gridTransition c zero true) false = zero := by
  let family := gridColorFamily c dimension
  let positive := gridSide_positive c dimension
  let width := gridSlotWidth c
  let source := Kuhn.GridCell.start c.inputs.length (gridSide c)
  have fitHeight := gridSlot_dimension_fits c
  have fitSide := gridSlot_side_fits c
  dsimp only
  rw [gridTransition, dite_eq_left dimension, gridTransition, dite_eq_left dimension]
  rw [show List.replicate (gridWireWidth c) false = source.bits width from
    (Kuhn.GridCell.start_bits c.inputs.length (gridSide c) width).symm]
  rw [source.step_bits family positive width fitHeight fitSide,
    Kuhn.GridCell.step_bits family positive width fitHeight fitSide]
  exact congrArg (Kuhn.GridCell.bits width)
    (source.step_back_of_port family positive true .up (Kuhn.GridCell.start_outgoing family dimension))

def recoverGridAnswer (x : Instance) (wires : Bits) : Answer :=
  if !x.valid then .invalidInstance
  else if 0 < x.circuit.inputs.length then
    match Kuhn.decodeGridBits x.circuit.inputs.length (gridSide x.circuit) (gridSlotWidth x.circuit) wires with
    | some cell => recoverCircuitAnswer x.circuit (gridEndpointPoint x.circuit cell)
    | none => .invalidInstance
  else recoverCircuitAnswer x.circuit []

theorem recoverGridAnswer_invalid (x : Instance) (invalid : x.valid = false) (wires : Bits) :
    IsSolution x (recoverGridAnswer x wires) := by
  simp [recoverGridAnswer, IsSolution, check, invalid]

theorem recoverGridAnswer_zeroDimensional (x : Instance) (valid : x.valid = true)
    (zero : x.circuit.inputs.length = 0) (wires : Bits) :
    IsSolution x (recoverGridAnswer x wires) := by
  have syntaxOk := valid
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at syntaxOk
  have outZero : x.circuit.outputs.length = 0 := syntaxOk.1.2.symm.trans zero
  have unit : ([] : List Rational).all inUnit = true := rfl
  have residual (i : Nat) (h : i < x.circuit.outputs.length) :
      |(onOutput x.circuit (x.circuit.evaluate []) i).toRat - (read [] i).toRat| ≤
        rationalSampleTolerance (computeConstraints (x.circuit,x.circuit.evaluate [])).length
          (CircuitRegionBounds.columns x.circuit) (CircuitRegionBounds.fieldWidth x.circuit) := by
    rw [outZero] at h
    omega
  simp only [recoverGridAnswer, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero, lt_irrefl]
  exact recoverCircuitAnswer_correct x valid [] zero.symm unit residual
    (recoverCircuitAnswer_size x valid [] zero.symm unit (by simp) residual)

theorem recoverGridAnswer_break (x : Instance) (valid : x.valid = true)
    (dimension : 0 < x.circuit.inputs.length) (wires : Bits) (direction : Bool)
    (notStart : wires ≠ List.replicate (gridWireWidth x.circuit) false)
    (broken : gridTransition x.circuit (gridTransition x.circuit wires direction) (!direction) ≠ wires) :
    IsSolution x (recoverGridAnswer x wires) := by
  have bad := broken
  simp only [gridTransition, dite_eq_left dimension] at bad
  obtain ⟨cell, decoded, other, endpoint⟩ := Kuhn.stepGridBits_break (gridColorFamily x.circuit dimension)
    (gridSide_positive x.circuit dimension) (gridSlotWidth x.circuit) (gridSlot_dimension_fits x.circuit)
    (gridSlot_side_fits x.circuit) wires direction notStart bad
  simp only [recoverGridAnswer, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, dimension, decoded]
  exact gridEndpointAnswer_correct x valid dimension cell direction other endpoint

theorem gridEndpoint_of_EndOfLine (x : Instance)
    (dimension : 0 < x.circuit.inputs.length) (y : EndOfLine.Instance) (yValid : y.valid = true)
    (width : y.successor.inputWidth = gridWireWidth x.circuit)
    (next : ∀ w, w.length = gridWireWidth x.circuit → y.successor.eval w = gridTransition x.circuit w true)
    (prev : ∀ w, w.length = gridWireWidth x.circuit → y.predecessor.eval w = gridTransition x.circuit w false)
    (a : EndOfLine.Answer) (accepted : EndOfLine.IsSolution y a) :
    ∃ w, a = .vertex w ∧ ∃ outgoing : Bool,
      w ≠ List.replicate (gridWireWidth x.circuit) false ∧
        gridTransition x.circuit (gridTransition x.circuit w outgoing) (!outgoing) ≠ w := by
  cases a with
  | invalidInstance => simp [EndOfLine.IsSolution, EndOfLine.check, yValid] at accepted
  | vertex w =>
    refine ⟨w,rfl, ?_⟩
    have zero : y.zero = List.replicate (gridWireWidth x.circuit) false := by
      change y.successor.inputs.map (Function.const Unit false) = _
      rw [List.map_const, ← width]
      rfl
    simp only [EndOfLine.IsSolution, EndOfLine.check, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at accepted
    have size := accepted.1.2.trans width
    have preserved (outgoing : Bool) :
        (gridTransition x.circuit w outgoing).length = gridWireWidth x.circuit :=
      (gridTransition_length x.circuit w outgoing).trans size
    rcases accepted.2 with back | ⟨other,forward⟩
    · rw [next w size, prev _ (preserved true)] at back
      have notZero : w ≠ List.replicate (gridWireWidth x.circuit) false := by
        intro eq
        exact back (eq ▸ gridTransition_source_back x.circuit dimension)
      exact ⟨true,notZero,back⟩
    · rw [prev w size, next _ (preserved false)] at forward
      exact ⟨false,zero ▸ other,forward⟩

/-- Correct-width circuit evaluations suffice to recover every accepted answer. -/
theorem recoverGridAnswer_of_EndOfLine (x : Instance) (valid : x.valid = true)
    (dimension : 0 < x.circuit.inputs.length) (y : EndOfLine.Instance) (yValid : y.valid = true)
    (width : y.successor.inputWidth = gridWireWidth x.circuit)
    (next : ∀ w, w.length = gridWireWidth x.circuit → y.successor.eval w = gridTransition x.circuit w true)
    (prev : ∀ w, w.length = gridWireWidth x.circuit → y.predecessor.eval w = gridTransition x.circuit w false)
    (a : EndOfLine.Answer) (accepted : EndOfLine.IsSolution y a) :
    ∃ w, a = .vertex w ∧ IsSolution x (recoverGridAnswer x w) := by
  obtain ⟨w, vertex, outgoing, other, broken⟩ :=
    gridEndpoint_of_EndOfLine x dimension y yValid width next prev a accepted
  exact ⟨w,vertex,recoverGridAnswer_break x valid dimension w outgoing other broken⟩

end TFNP.LinearFixpoint
