import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PenaltyDerivative

/-!
# The gate output equations at a quadratic KKT point

Earlier penalties cannot read a gate's output wire. Its own derivative
enforces clipping, and the later penalties shift the affine input.
-/

namespace TFNP.QuadraticKKT.Backpropagation

private theorem gateDerivative_future_wire (g : AffineGate) (n i j : Nat) (k : Rat) (x : Nat → Rat)
    (ready : g.ValidAt i) (order : i < j) (wire : j < n) :
    let v := gateVariables n i
    let d := coordinateDirection j
    gateDerivative k (g.value x 0) (x v.output) (x v.upper) (x v.lower)
      (g.linear d) (d v.output) (d v.upper) (d v.lower) = 0 := by
  have left : g.left ≠ j := (ready.1.trans order).ne
  have right : g.right ≠ j := (ready.2.1.trans order).ne
  have upper : n+2*(i-2) ≠ j := by omega
  have lower : n+2*(i-2)+1 ≠ j := by omega
  simp [gateVariables, gateDerivative, AffineGate.linear, coordinateDirection, left, right, order.ne, upper, lower]

private theorem gateDerivative_output_wire (g : AffineGate) (n i : Nat) (k : Rat) (x : Nat → Rat)
    (ready : g.ValidAt i) (wire : i < n) :
    let v := gateVariables n i
    let d := coordinateDirection i
    gateDerivative k (g.value x 0) (x v.output) (x v.upper) (x v.lower)
      (g.linear d) (d v.output) (d v.upper) (d v.lower) = 2*(x i-g.value x 0) := by
  have upper : n+2*(i-2) ≠ i := by omega
  have lower : n+2*(i-2)+1 ≠ i := by omega
  simp [gateVariables, gateDerivative, AffineGate.linear, coordinateDirection,
    ready.1.ne, ready.2.1.ne, upper, lower]

theorem penaltyDerivative_output (n i : Nat) (gates : List AffineGate) (x : Nat → Rat)
    (k decay weight : Rat) (endAt : i+gates.length ≤ n) (ready : CircuitReady i gates)
    (j : Nat) (index : j < gates.length) :
    let output := i+j
    let a := gates[j].value x 0
    let scale := weight*decay^j
    let d := coordinateDirection output
    penaltyDerivative n k decay x d i weight gates =
      2*scale*(x output-a) +
        penaltyDerivative n k decay x d (output+1) (scale*decay) (gates.drop (j+1)) := by
  induction gates generalizing i weight j with
  | nil => simp at index
  | cons g rest ih =>
    obtain ⟨ready, tail⟩ := ready
    have room : i+1+rest.length ≤ n := by simp only [List.length_cons] at endAt; omega
    cases j with
    | zero =>
      have step := gateDerivative_output_wire g n i k x ready (by omega)
      simp only [Nat.add_zero, List.getElem_cons_zero, penaltyDerivative, step, List.drop_succ_cons,
        List.drop_zero, pow_zero, mul_one]
      ring
    | succ j =>
      have h : j < rest.length := by simpa using index
      have step := gateDerivative_future_wire g n i (i+(j+1)) k x ready (by omega) (by omega)
      have after := ih (i+1) (weight*decay) room tail j h
      have same : i+1+j = i+(j+1) := by omega
      rw [same] at after
      simp only [List.getElem_cons_succ, List.drop_succ_cons, penaltyDerivative, step, mul_zero,
        zero_add, after, pow_succ]
      ring_nf

/-- Every gate output at a KKT point is its affine input clipped after
subtracting the normalized derivative of the remaining penalties. -/
theorem buildQuadratic_outputs (gates : List AffineGate) (k decay : Rational) (p : List Rational)
    (ready : CircuitReady 2 gates) (kDen : 0 < k.denominator) (decayDen : 0 < decay.denominator)
    (decayPos : 0 < decay.toRat) (accepted : IsSolution (buildQuadratic gates k decay) (.point p))
    (j : Nat) (inside : j < gates.length) :
    let x := fun i => (RationalCircuit.read p i).toRat
    let output := 2+j
    let a := gates[j].value x 0
    let scale := decay.toRat^j
    let continuation := penaltyDerivative (gates.length+2) k.toRat decay.toRat x
      (coordinateDirection output) (output+1) (scale*decay.toRat) (gates.drop (j+1))
    x output = clip (a-continuation/(2*scale)) := by
  let x := fun i => (RationalCircuit.read p i).toRat
  have facts := (isSolution_point_iff _ _).mp accepted
  have width := facts.2.1.trans (buildQuadratic_width gates k decay)
  have point : 2+j < p.length := by omega
  obtain ⟨_,low,high,kkt⟩ := facts.2.2.1 _ point
  change CoordinateKKT (x (2+j)) ((buildQuadratic gates k decay).gradient x (2+j)) at kkt
  rw [buildQuadratic_gradient gates k decay x _ ready kDen decayDen,
    penaltyDerivative_output (gates.length+2) 2 gates x k.toRat decay.toRat 1 (by omega) ready j inside,
    one_mul] at kkt
  exact output_clipping _ _ _ _ (pow_pos decayPos j) low high kkt

end TFNP.QuadraticKKT.Backpropagation
