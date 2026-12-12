import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.AdjointBound
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PenaltyDerivative

/-!
# From the quadratic derivatives to circuit backpropagation

The derivative with respect to an earlier wire accumulates the later
penalties and the derivative this gate passes to either of its inputs.
At a KKT point the latter is the continuation derivative multiplied
by a clipping secant, which is the coefficient in the adjoint step.
-/

namespace TFNP.QuadraticKKT.Backpropagation

def continuationDerivative (n : Nat) (k decay : Rat) (x : Nat → Rat) (i : Nat)
    (weight : Rat) (later : List AffineGate) : Rat :=
  penaltyDerivative n k decay x (coordinateDirection i) (i+1) (weight*decay) later

def BackwardEquations (n : Nat) (k decay : Rat) (x : Nat → Rat) :
    Nat → Rat → List AffineGate → List SlopeStage → Prop
  | _, _, [], [] => True
  | i, weight, g :: gs, stage :: stages =>
    let v := gateVariables n i
    stage.gate = g ∧
      weight*(-2*(x i+k*x v.upper-k*x v.lower-g.value x 0)) =
        continuationDerivative n k decay x i weight gs * stage.slopes.mean ∧
      BackwardEquations n k decay x (i+1) (weight*decay) gs stages
  | _, _, _, _ => False

private theorem direction_before (g : AffineGate) (n i j : Nat) (k : Rat) (x : Nat → Rat)
    (wire : i < n) (before : j < i) :
    let v := gateVariables n i
    let d := coordinateDirection j
    let a := g.value x 0
    gateDerivative k a (x v.output) (x v.upper) (x v.lower)
      (g.linear d) (d v.output) (d v.upper) (d v.lower) =
        (-2*(x i+k*x v.upper-k*x v.lower-a)) *
          ((if g.left=j then g.leftWeight.toRat else 0) +
            (if g.right=j then g.rightWeight.toRat else 0)) := by
  have upper : n+2*(i-2) ≠ j := by omega
  have lower : n+2*(i-2)+1 ≠ j := by omega
  simp only [gateVariables, gateDerivative, AffineGate.linear, coordinateDirection,
    Nat.ne_of_gt before, upper, lower, ↓reduceIte, mul_zero, add_zero]
  by_cases left : g.left = j <;> by_cases right : g.right = j <;>
    simp only [left, right, ↓reduceIte, mul_zero, mul_one]

theorem backwardEquations_length {n : Nat} {k decay : Rat} {x : Nat → Rat}
    {i : Nat} {weight : Rat} {gates : List AffineGate} {stages : List SlopeStage}
    (tracks : BackwardEquations n k decay x i weight gates stages) :
    stages.length = gates.length := by
  induction gates generalizing i weight stages with
  | nil => cases stages <;> simp [BackwardEquations] at tracks ⊢
  | cons g gs ih =>
    cases stages with
    | nil => exact False.elim tracks
    | cons stage stages =>
      simp only [List.length_cons, Nat.add_right_cancel_iff]
      exact ih tracks.2.2

private def outputCoefficients (last : Nat) (weight : Rat) : Nat → Rat :=
  fun j => weight * coordinateDirection j last

/-- The derivatives on the already-introduced wires are the linear
coefficients obtained by backpropagating the weighted final output. -/
theorem penaltyDerivative_adjoint (n i : Nat) (k decay weight : Rat) (x : Nat → Rat)
    (gates : List AffineGate) (stages : List SlopeStage)
    (endAt : i+gates.length = n)
    (tracks : BackwardEquations n k decay x i weight gates stages)
    {j : Nat} (before : j < i) :
    penaltyDerivative n k decay x (coordinateDirection j) i weight gates =
      adjointSlope stages i (outputCoefficients (n-1) (weight*decay^gates.length)) j := by
  induction gates generalizing i weight stages j with
  | nil =>
    cases stages with
    | nil =>
      have atEnd : i = n := by simpa using endAt
      simp [penaltyDerivative, adjointSlope, outputCoefficients, atEnd]
    | cons _ _ => exact False.elim tracks
  | cons g gs ih =>
    cases stages with
    | nil => exact False.elim tracks
    | cons stage stages =>
      obtain ⟨gate, sent, tail⟩ := tracks
      have inside : i < n := by simp only [List.length_cons] at endAt; omega
      have next : i+1+gs.length = n := by simp only [List.length_cons] at endAt; omega
      have earlier := direction_before g n i j k x inside before
      have outputTail := ih (i+1) (weight*decay) stages next tail (Nat.lt_succ_self i)
      have wireTail := ih (i+1) (weight*decay) stages next tail (before.trans (Nat.lt_succ_self i))
      have scale : (weight*decay)*decay^gs.length = weight*decay^(gs.length+1) := by
        rw [pow_succ]
        ring
      unfold continuationDerivative at sent
      rw [outputTail, scale] at sent
      rw [scale] at wireTail
      simp only [penaltyDerivative, earlier, List.length_cons, adjointSlope, adjointStep,
        gate, wireTail]
      rw [← mul_assoc, sent, add_comm]

theorem continuationDerivative_abs_le (n i : Nat) (k decay weight : Rat) (x : Nat → Rat)
    (gs : List AffineGate) (stages : List SlopeStage)
    (endAt : i+1+gs.length = n)
    (tracks : BackwardEquations n k decay x (i+1) (weight*decay) gs stages)
    (nonneg : 0 ≤ (weight*decay)*decay^gs.length)
    (bounds : ∀ s ∈ stages,
      (0 ≤ s.slopes.mean ∧ s.slopes.mean ≤ 1) ∧
        |s.gate.leftWeight.toRat|+|s.gate.rightWeight.toRat| ≤ k) :
    |continuationDerivative n k decay x i weight gs| ≤
      (1+k)^gs.length * ((weight*decay)*decay^gs.length) := by
  let b := (weight*decay)*decay^gs.length
  have initial (l : Nat) (_ : l < i+1+stages.length) :
      |outputCoefficients (n-1) b l| ≤ b := by
    have bNonneg : 0 ≤ b := nonneg
    by_cases same : n-1 = l
    · simp [outputCoefficients,coordinateDirection,same,abs_of_nonneg bNonneg]
    · simpa [outputCoefficients,coordinateDirection,same] using bNonneg
  unfold continuationDerivative
  rw [penaltyDerivative_adjoint n (i+1) k decay (weight*decay) x gs stages endAt tracks
    (Nat.lt_succ_self i)]
  simpa only [backwardEquations_length tracks] using
    adjointSlope_abs_le stages (i+1) i k b _ (Nat.lt_succ_self i) initial bounds

private theorem orderedStages_of_equations (n i : Nat) (k decay weight : Rat) (x : Nat → Rat)
    (gs : List AffineGate) (stages : List SlopeStage) (ready : CircuitReady i gs)
    (tracks : BackwardEquations n k decay x i weight gs stages) : orderedStages stages i := by
  induction gs generalizing i weight stages with
  | nil =>
    cases stages with
    | nil => trivial
    | cons _ _ => exact False.elim tracks
  | cons g gs ih =>
    cases stages with
    | nil => exact False.elim tracks
    | cons stage stages =>
      obtain ⟨same,_,tail⟩ := tracks
      exact ⟨same ▸ ready.1.1, same ▸ ready.1.2.1, ih _ _ _ ready.2 tail⟩

theorem pairing_outputCoefficients (n : Nat) (output : Nat) (width : output < n)
    (scale : Rat) (x : Nat → Rat) :
    pairing n (outputCoefficients output scale) x = scale*x output := by
  unfold pairing
  rw [Finset.sum_eq_single output]
  · simp [outputCoefficients,coordinateDirection]
  · intro j _ h
    simp [outputCoefficients,coordinateDirection,h.symm]
  · intro missing
    exact False.elim (missing (Finset.mem_range.mpr width))

/-- The derivatives on the two inputs give the mean circuit slope
in any input direction, scaled by the weight of the output. -/
theorem penaltyDerivative_inputs (gates : List AffineGate) (stages : List SlopeStage)
    (k decay : Rat) (x d : Nat → Rat) (ready : CircuitReady 2 gates)
    (tracks : BackwardEquations (2+gates.length) k decay x 2 1 gates stages) :
    let n := 2+gates.length
    decay^gates.length * meanSlope stages 2 d (n-1) =
      penaltyDerivative n k decay x (coordinateDirection 0) 2 1 gates*d 0 +
      penaltyDerivative n k decay x (coordinateDirection 1) 2 1 gates*d 1 := by
  let n := 2+gates.length
  have len := backwardEquations_length tracks
  have order := orderedStages_of_equations n 2 k decay 1 x gates stages ready tracks
  have pair := pairing_meanSlope stages 2 order (outputCoefficients (n-1) (1*decay^gates.length)) d
  rw [len, pairing_outputCoefficients n (n-1) (by dsimp only [n]; omega)] at pair
  change decay^gates.length * meanSlope stages 2 d (n-1) = _
  rw [← one_mul (decay^gates.length), pair]
  rw [penaltyDerivative_adjoint n 2 k decay 1 x gates stages rfl tracks (by decide : 0 < 2),
    penaltyDerivative_adjoint n 2 k decay 1 x gates stages rfl tracks (by decide : 1 < 2)]
  simp only [pairing, show (2 : Nat) = 1+1 by decide, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]

end TFNP.QuadraticKKT.Backpropagation
