import TFNP.Problems.Brouwer.Semantics
import TFNP.Reductions.LinearFixpointToEndOfLine.CircuitRecoverySize
import TFNP.Reductions.LinearFixpointToEndOfLine.DenseRecoveryParams
import TFNP.Reductions.LinearFixpointToEndOfLine.IntegerRecoveryProgram

/-! # Exact linear recovery from a checked Brouwer sample -/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt LinearSystem

def linearLipschitzTicks (c : Circuit) : List Unit :=
  (() :: measureTicks c).flatMap (fun _ => c.gates.map (fun _ => ()))

theorem linearLipschitzTicks_length (c : Circuit) :
    (linearLipschitzTicks c).length = c.lipschitzExponent := by
  have flat (xs ys : List Unit) : (xs.flatMap fun _ => ys).length = xs.length * ys.length := by
    induction xs with
    | nil => simp
    | cons _ rest ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp only [linearLipschitzTicks, flat, List.length_cons, List.length_map, measureTicks_length,
    Circuit.lipschitzExponent]

def brouwerInstance (x : Instance) : Brouwer.Instance :=
  let mesh := powerFor (2, meshTicks x.circuit)
  let lipschitz := powerFor (2, linearLipschitzTicks x.circuit)
  ⟨x.circuit, x.weights, mesh, ⟨Int.ofNat (lipschitz + 2), mesh⟩, lipschitz⟩

theorem brouwerInstance_mesh (x : Instance) : (brouwerInstance x).mesh = gridMesh x.circuit := by
  simp only [brouwerInstance, powerFor_eq, meshTicks_length, gridMesh]

theorem brouwerInstance_lipschitz (x : Instance) :
    (brouwerInstance x).lipschitz = 2^x.circuit.lipschitzExponent := by
  simp only [brouwerInstance, powerFor_eq, linearLipschitzTicks_length]

theorem brouwerInstance_tolerance (x : Instance) :
    (brouwerInstance x).epsilon.toRat =
      ((2 : Rat)^x.circuit.lipschitzExponent + 2) / (gridMesh x.circuit : Rat) := by
  rw [Rational.toRat_eq_div]
  change (((brouwerInstance x).lipschitz + 2 : Nat) : Rat) / (brouwerInstance x).mesh = _
  rw [brouwerInstance_mesh, brouwerInstance_lipschitz]
  push_cast
  rfl

theorem brouwerInstance_epsilon_pos (x : Instance) : 0 < (brouwerInstance x).epsilon.denominator := by
  change 0 < (brouwerInstance x).mesh
  rw [brouwerInstance_mesh]
  exact gridMesh_positive _

theorem brouwerInstance_valid (x : Instance) (valid : x.valid = true) : (brouwerInstance x).valid = true := by
  have source := valid
  simp only [Instance.valid, Bool.and_eq_true_iff, beq_iff_eq] at source
  have meshPos : 0 < (brouwerInstance x).mesh := brouwerInstance_epsilon_pos x
  have epsilonPos : 0 < (brouwerInstance x).epsilon.numerator := by
    change (0 : Int) < ((brouwerInstance x).lipschitz + 2 : Nat)
    exact_mod_cast (show 0 < (brouwerInstance x).lipschitz + 2 by omega)
  have fits : (brouwerInstance x).epsilon.le (brouwerInstance x).epsilon = true :=
    (Rational.le_iff_of_pos meshPos meshPos).mpr le_rfl
  simp only [Brouwer.Instance.valid, Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨source.1.1, source.1.2⟩, meshPos⟩, meshPos⟩, epsilonPos⟩, fits⟩

abbrev BrouwerRecoveryInput := Instance × Brouwer.Answer
abbrev BrouwerRecoverySample := Instance × Brouwer.Sample

def prepareBrouwerSample (input : BrouwerRecoveryInput) : BrouwerRecoverySample :=
  let (x, answer) := input
  (x, match answer with | .approximate sample => sample | _ => ⟨[], []⟩)

def brouwerRecoveryRegion (input : BrouwerRecoverySample) : IntegerRecoveryInput :=
  let (x, sample) := input
  let rows := computeDenseConstraints (x.circuit, sample.trace)
  denseRecoveryWithTicks (rows, sample.point ++ sample.trace, circuitFieldTicks x.circuit)

def finishBrouwerRecovery (input : BrouwerRecoverySample × List Rational) : Answer :=
  let ((x, _), result) := input
  if x.valid then
    .fixedPoint (result.take x.circuit.inputs.length) (result.drop x.circuit.inputs.length)
  else .invalidInstance

def recoverBrouwer (input : BrouwerRecoveryInput) : Answer :=
  let sample := prepareBrouwerSample input
  finishBrouwerRecovery (sample, integerRecoveryProgram (brouwerRecoveryRegion sample))

private theorem noBrouwerViolation (x : Instance) (valid : x.valid = true)
    (left right : Brouwer.Sample) (axis : Nat) (leftOK : left.check (brouwerInstance x) = true)
    (rightOK : right.check (brouwerInstance x) = true) :
    Brouwer.violatesLipschitz (brouwerInstance x) left right axis = false := by
  have source := valid
  simp only [Instance.valid, Bool.and_eq_true_iff, beq_iff_eq, Circuit.checkWeights] at source
  have square : x.circuit.inputs.length = x.circuit.outputs.length := source.1.2
  by_cases violation : Brouwer.violatesLipschitz (brouwerInstance x) left right axis = true
  · obtain ⟨axisBound, exceeds⟩ := (Brouwer.violatesLipschitz_iff _ _ _ _ leftOK rightOK).mp violation
    obtain ⟨leftWidth, leftCube, _, _⟩ := left.checked leftOK
    obtain ⟨rightWidth, rightCube, _, _⟩ := right.checked rightOK
    let gap := fun i => |(read left.point i).toRat - (read right.point i).toRat|
    have axisInside : axis < x.circuit.inputs.length := square.symm ▸ axisBound
    have nonempty : (Finset.range x.circuit.inputs.length).Nonempty := ⟨axis, Finset.mem_range.mpr axisInside⟩
    obtain ⟨i, inside, maximal⟩ := Finset.exists_max_image _ gap nonempty
    have canonical {p : List Rational} (cube : p.all inUnit = true) : p.all Rational.valid = true :=
      List.all_eq_true.mpr fun q h => ((inUnit_iff q).mp (List.all_eq_true.mp cube q h)).1
    have bounded := x.circuit.clampedOutput_difference source.1.1.1.1 (linearBlock_of_check _ source.2)
      left.point right.point leftWidth rightWidth (canonical leftCube) (canonical rightCube)
      (gap i) (abs_nonneg _) (fun j hj => maximal j (Finset.mem_range.mpr hj)) axis axisBound
    have beyond := exceeds i (Finset.mem_range.mp inside)
    rw [brouwerInstance_lipschitz, Nat.cast_pow, Nat.cast_ofNat] at beyond
    exact False.elim ((not_lt_of_ge bounded) beyond)
  · exact Bool.eq_false_iff.mpr violation

private theorem recoverBrouwer_eq (x : Instance) (valid : x.valid = true) (sample : Brouwer.Sample)
    (trace : sample.trace = x.circuit.evaluate sample.point) :
    recoverBrouwer (x, .approximate sample) = recoverCircuitAnswer x.circuit sample.point := by
  have region : brouwerRecoveryRegion (x, sample) =
      denseRecoveryInput (computeDenseConstraints (x.circuit, x.circuit.evaluate sample.point))
        (sample.point ++ x.circuit.evaluate sample.point) (CircuitRegionBounds.fieldWidth x.circuit) := by
    simp only [brouwerRecoveryRegion, trace, denseRecoveryWithTicks_eq, circuitFieldTicks_length]
  change finishBrouwerRecovery ((x, sample), integerRecoveryProgram (brouwerRecoveryRegion (x, sample))) = _
  rw [region, integerRecoveryProgram_eq]
  simp only [finishBrouwerRecovery, valid, ↓reduceIte]
  rfl

theorem recoverBrouwer_correct (x : Instance) (a : Brouwer.Answer)
    (accepted : Brouwer.IsSolution (brouwerInstance x) a) : IsSolution x (recoverBrouwer (x, a)) := by
  cases valid : x.valid with
  | false =>
    cases a <;> simp [recoverBrouwer, prepareBrouwerSample, finishBrouwerRecovery, IsSolution, check, valid]
  | true =>
    cases a with
    | invalidInstance => simp [Brouwer.IsSolution, Brouwer.check, brouwerInstance_valid x valid] at accepted
    | approximate sample =>
      simp only [Brouwer.IsSolution, Brouwer.check, Bool.and_eq_true_iff, decide_eq_true_eq] at accepted
      obtain ⟨width, unit, divides, trace⟩ := sample.checked accepted.1.2
      have source := valid
      simp only [Instance.valid, Bool.and_eq_true_iff, beq_iff_eq] at source
      have residual (i : Nat) (hi : i < x.circuit.outputs.length) :
          |(onOutput x.circuit (x.circuit.evaluate sample.point) i).toRat - (read sample.point i).toRat| ≤
            rationalSampleTolerance (computeConstraints (x.circuit, x.circuit.evaluate sample.point)).length
              (CircuitRegionBounds.columns x.circuit) (CircuitRegionBounds.fieldWidth x.circuit) := by
        have approx := (Brouwer.approximate_iff _ _ accepted.1.2 (brouwerInstance_epsilon_pos x)).mp accepted.2
          i (source.1.2.symm ▸ hi)
        rw [brouwerInstance_tolerance] at approx
        exact approx.trans (residual_tol_mesh _ _ (computeConstraints_length_le ..))
      simp only [brouwerInstance_mesh] at divides
      rw [recoverBrouwer_eq x valid sample trace]
      exact recoverCircuitAnswer_correct x valid sample.point width unit residual
        (recoverCircuitAnswer_size x valid sample.point width unit divides residual)
    | lipschitzViolation left right axis =>
      simp only [Brouwer.IsSolution, Brouwer.check, Bool.and_eq_true_iff, decide_eq_true_eq] at accepted
      exact False.elim (Bool.false_ne_true
        ((noBrouwerViolation x valid left right axis accepted.1.1.2 accepted.1.2).symm.trans accepted.2))

end TFNP.LinearFixpoint
