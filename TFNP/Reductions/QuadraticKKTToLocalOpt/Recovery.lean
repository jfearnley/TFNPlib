import TFNP.Problems.QuadraticKKT.Objective
import TFNP.Reductions.QuadraticKKTToLinearFixpoint
import TFNP.Reductions.LinearFixpointToBrouwer.Program

/-! # Recovering an exact KKT point from a coordinatewise grid minimum -/

namespace TFNP.QuadraticKKT

open RationalCircuit ContinuousLocalOpt LinearFixpoint LinearSystem

private def axisPoint (n axis : Nat) : List Rational :=
  (List.range n).map fun j => if j = axis then Rational.one else Rational.zero

private theorem read_zeros (n j : Nat) : read (List.replicate n Rational.zero) j = Rational.zero := by
  by_cases inside : j < n
  · simp [RationalCircuit.read, List.getElem?_eq_getElem (by simpa using inside :
      j < (List.replicate n Rational.zero).length)]
  · simp [RationalCircuit.read, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside :
      (List.replicate n Rational.zero).length ≤ j)]

private theorem axisPoint_read (n axis j : Nat) (inside : axis < n) :
    (read (axisPoint n axis) j).toRat = Function.update (fun _ : Nat => (0 : Rat)) axis 1 j := by
  by_cases h : j < n
  · by_cases eq : j = axis
    · subst j
      simp [axisPoint, RationalCircuit.read, inside]
    · simp [axisPoint, RationalCircuit.read, h, eq]
  · have outside : (axisPoint n axis).length ≤ j := by simpa [axisPoint] using Nat.le_of_not_gt h
    have distinct : j ≠ axis := fun eq => h (eq ▸ inside)
    simp [RationalCircuit.read, List.getElem?_eq_none outside, Function.update_of_ne distinct]

private theorem diagonal_le (g : Instance) (good : g.valid = true) {i : Nat} (hi : i < g.linear.length) :
    g.diagonal i ≤ (2 : Rat)^(descentCircuit g).lipschitzExponent + 2 := by
  let c := descentCircuit g
  let zeroes := List.replicate g.linear.length Rational.zero
  let oneAxis := axisPoint g.linear.length i
  let portsZero := fun j => (read zeroes j).toRat
  let portsAxis := fun j => (read oneAxis j).toRat
  let valuesZero := fun j => (read (c.evaluate zeroes) j).toRat
  let valuesAxis := fun j => (read (c.evaluate oneAxis) j).toRat
  have portsZeroEq : portsZero = fun _ => 0 := by funext j; simp [portsZero, zeroes, read_zeros]
  have portsAxisEq : portsAxis = Function.update portsZero i (portsZero i + 1) := by
    rw [portsZeroEq]
    funext j
    simpa only [zero_add] using axisPoint_read g.linear.length i j hi
  have goodZero : zeroes.all Rational.valid = true := by
    apply List.all_eq_true.mpr
    intro q hq
    have eq := List.eq_of_mem_replicate hq
    simpa [eq] using (by simp [Rational.zero, Rational.valid_iff] : Rational.zero.valid = true)
  have goodAxis : oneAxis.all Rational.valid = true := by
    apply List.all_eq_true.mpr
    intro q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    split <;> simp [Rational.one, Rational.zero, Rational.valid_iff]
  have valid := descentCircuit_valid g good
  have evZero : Evaluated portsZero valuesZero 0 c.gates :=
    c.evaluated zeroes valid (by simp [c, zeroes, descentCircuit_inputCount]) goodZero
  have evAxis : Evaluated portsAxis valuesAxis 0 c.gates :=
    c.evaluated oneAxis valid (by simp [c, oneAxis, axisPoint, descentCircuit_inputCount]) goodAxis
  have close (j : Nat) (_ : j < c.inputs.length) : |portsZero j - portsAxis j| ≤ 1 := by
    rw [portsAxisEq, portsZeroEq]
    by_cases eq : j = i <;> simp [eq]
  have inside : i < c.outputs.length := by simpa [c, descentCircuit_outputCount] using hi
  let wire := c.outputs[i]
  have wireBound : wire < c.gates.length := by
    have fields := valid
    simp only [Circuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at fields
    exact fields.2 _ (List.getElem_mem inside)
  have difference := c.evaluated_difference valid (descentCircuit_linear g) _ _ _ _ evZero evAxis
    1 zero_le_one close wire wireBound
  have upper : |valuesZero wire - valuesAxis wire| ≤ (2 : Rat)^c.lipschitzExponent := by
    change _ ≤ (2 : Rat)^((c.measure+1)*c.gates.length)
    rw [pow_mul]
    change _ ≤ c.lipschitzBase^c.gates.length
    have one : 1 ≤ c.lipschitzBase := (by decide : (1 : Rat) ≤ 2).trans c.two_le_lipschitzBase
    exact (by simpa only [mul_one] using difference :
      |valuesZero wire - valuesAxis wire| ≤ c.lipschitzBase^(wire+1)).trans
        (pow_le_pow_right₀ one (Nat.succ_le_of_lt wireBound))
  have equationZero := descentCircuit_evaluated g good evZero hi
  have equationAxis := descentCircuit_evaluated g good evAxis hi
  change valuesZero (c.outputs[i]?.getD 0) = _ at equationZero
  change valuesAxis (c.outputs[i]?.getD 0) = _ at equationAxis
  rw [List.getElem?_eq_getElem inside, Option.getD_some] at equationZero equationAxis
  change valuesZero wire = _ at equationZero
  change valuesAxis wire = _ at equationAxis
  rw [equationZero, equationAxis, portsAxisEq, g.gradient_update_same,
    Function.update_self] at upper
  have hZero : portsZero i = 0 := congrFun portsZeroEq i
  rw [hZero, zero_add] at upper
  linarith [(abs_le.mp upper).2, show (0 : Rat) ≤ 2^c.lipschitzExponent by positivity]

set_option maxHeartbeats 1200000 in
/-- A grid minimum gives a fixed point to the precision needed for exact
rational recovery, using the same mesh as the linear fixed-point proof. -/
theorem gridMinimum_recovers (g : Instance) (good : g.valid = true) (p : List Rational)
    (width : p.length = g.linear.length)
    (unit : p.all inUnit = true)
    (mesh : ∀ q ∈ p, q.denominator ∣ gridMesh (descentCircuit g))
    (localMin :
      let x := fun i => (read p i).toRat
      let step := 1 / (gridMesh (descentCircuit g) : Rat)
      ∀ i < p.length,
        (0 < x i → g.objective x ≤ g.objective (Function.update x i (x i + (-step)))) ∧
        (x i < 1 → g.objective x ≤ g.objective (Function.update x i (x i + step)))) :
    IsSolution g (recover (g, recoverCircuitAnswer (descentCircuit g) p)) := by
  let c := descentCircuit g
  let x := fun i => (read p i).toRat
  let step := 1 / (gridMesh c : Rat)
  let curvature := (2 : Rat)^c.lipschitzExponent + 2
  have goodPoint : p.all Rational.valid = true :=
    List.all_eq_true.mpr fun q member => ((inUnit_iff q).mp (List.all_eq_true.mp unit q member)).1
  have pointWidth : p.length = c.inputs.length := width.trans (descentCircuit_inputCount g).symm
  have evaluated := c.evaluated p (descentCircuit_valid g good) pointWidth.symm goodPoint
  have stepPos : 0 < step := by
    unfold step
    exact div_pos one_pos (by exact_mod_cast gridMesh_positive c)
  have curvPos : 0 ≤ curvature := by dsimp [curvature]; positivity
  have tolerance : step * curvature = ((2 : Rat)^c.lipschitzExponent + 2) / (gridMesh c : Rat) := by
    change 1 / (gridMesh c : Rat) * curvature = curvature / (gridMesh c : Rat)
    rw [div_mul_eq_mul_div, one_mul]
  have residual (i : Nat) (hi : i < c.outputs.length) :
      |(onOutput c (c.evaluate p) i).toRat - (read p i).toRat| ≤
        rationalSampleTolerance (computeConstraints (c,c.evaluate p)).length
          (CircuitRegionBounds.columns c) (CircuitRegionBounds.fieldWidth c) := by
    have index : i < g.linear.length := (descentCircuit_outputCount g) ▸ hi
    have within : i < p.length := width.symm ▸ index
    have h := (List.all_eq_true.mp unit p[i] (List.getElem_mem within))
    have q : inUnit (read p i) = true := by
      simpa only [RationalCircuit.read, List.getElem?_eq_getElem within, Option.getD_some] using h
    obtain ⟨_, lo, hi⟩ := (inUnit_iff _).mp q
    have moves := localMin i within
    have signs := g.gradient_bounds_of_grid_localMin x i stepPos (diagonal_le g good index) moves.1 moves.2
    have decline := clampedResidual_le lo hi (mul_nonneg stepPos.le curvPos) signs.1 signs.2
    unfold onOutput
    have outputPos := ((Rational.valid_iff _).mp
      (c.evaluated_read_valid p (c.outputs[i]?.getD 0))).1
    rw [clamp_eq outputPos, descentCircuit_evaluated g good evaluated index]
    rw [tolerance] at decline
    exact decline.trans (residual_tol_mesh c _ (computeConstraints_length_le ..))
  have solved := recoverCircuitAnswer_correct (build g) (build_valid g good) p pointWidth unit residual
    (recoverCircuitAnswer_size (build g) (build_valid g good) p pointWidth unit mesh residual)
  exact quadraticKKTToLinearFixpointReduction.correct g _ solved

end TFNP.QuadraticKKT
