import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PenaltyDerivative

/-!
# A slack variable affects just one gate penalty

The auxiliary variables come after all circuit wires. No affine input
can read an auxiliary variable, and the two auxiliary variables of each
gate have their own positions.
-/

namespace TFNP.QuadraticKKT.Backpropagation

def GateVariables.slack (v : GateVariables) (lower : Bool) : Nat :=
  if lower then v.lower else v.upper

private theorem slack_ge (n i : Nat) (side : Bool) :
    n ≤ (gateVariables n i).slack side := by
  cases side with
  | false => simp [gateVariables, GateVariables.slack]
  | true => simp [gateVariables, GateVariables.slack]; omega

private theorem slack_not_used (n i j : Nat) (g : AffineGate) (k : Rat) (x : Nat → Rat)
    (side : Bool) (iLo : 2 ≤ i) (jLo : 2 ≤ j) (inside : i < n) (unequal : i ≠ j)
    (ready : g.ValidAt i) :
    let v := gateVariables n i
    let d := coordinateDirection ((gateVariables n j).slack side)
    gateDerivative k (g.value x 0) (x v.output) (x v.upper) (x v.lower)
      (g.linear d) (d v.output) (d v.upper) (d v.lower) = 0 := by
  have ge := slack_ge n j side
  have left : g.left ≠ (gateVariables n j).slack side := by have := ready.1; omega
  have right : g.right ≠ (gateVariables n j).slack side := by have := ready.2.1; omega
  have out : (gateVariables n i).output ≠ (gateVariables n j).slack side := by
    change i ≠ _
    omega
  have upper : (gateVariables n i).upper ≠ (gateVariables n j).slack side := by
    cases side <;> simp only [gateVariables, GateVariables.slack, Bool.false_eq_true, ↓reduceIte] <;> omega
  have lower : (gateVariables n i).lower ≠ (gateVariables n j).slack side := by
    cases side <;> simp only [gateVariables, GateVariables.slack, Bool.false_eq_true, ↓reduceIte] <;> omega
  simp [gateDerivative, AffineGate.linear, coordinateDirection, left, right, out, upper, lower]

private theorem slack_before_tail (n i j : Nat) (gates : List AffineGate)
    (iLo : 2 ≤ i) (jLo : 2 ≤ j) (before : j < i) (endAt : i+gates.length ≤ n)
    (ready : CircuitReady i gates) (side : Bool) (k decay weight : Rat) (x : Nat → Rat) :
    penaltyDerivative n k decay x (coordinateDirection ((gateVariables n j).slack side)) i weight gates = 0 := by
  induction gates generalizing i weight with
  | nil =>
    have upper := slack_ge n j side
    have notOutput : i-1 ≠ (gateVariables n j).slack side := by simp only [List.length_nil] at endAt; omega
    simp [penaltyDerivative, coordinateDirection, notOutput]
  | cons g gs ih =>
    obtain ⟨head, tail⟩ := ready
    have inside : i < n := by simp only [List.length_cons] at endAt; omega
    have skip := slack_not_used n i j g k x side iLo jLo inside (by omega) head
    have rest := ih (i+1) (by omega) (by omega) (by simp only [List.length_cons] at endAt; omega)
      tail (weight*decay)
    simp only [penaltyDerivative, skip, mul_zero, rest, add_zero]

private theorem slack_at_head (n i : Nat) (g : AffineGate) (k : Rat) (x : Nat → Rat)
    (side : Bool) (inside : i < n) (ready : g.ValidAt i) :
    let v := gateVariables n i
    let d := coordinateDirection (v.slack side)
    gateDerivative k (g.value x 0) (x v.output) (x v.upper) (x v.lower)
      (g.linear d) (d v.output) (d v.upper) (d v.lower) =
        if side then 2*k*(k*x v.lower + g.value x 0) else 2*k*(1+k*x v.upper-g.value x 0) := by
  let v := gateVariables n i
  have ge : n ≤ v.slack side := slack_ge n i side
  have left : g.left ≠ v.slack side := by have := ready.1; omega
  have right : g.right ≠ v.slack side := by have := ready.2.1; omega
  have out : v.output ≠ v.slack side := by change i ≠ _; omega
  have upperLower : v.upper ≠ v.lower := by simp [v, gateVariables]
  cases side
  · change gateDerivative k (g.value x 0) (x v.output) (x v.upper) (x v.lower)
      (g.linear (coordinateDirection (v.slack false))) (coordinateDirection (v.slack false) v.output)
        (coordinateDirection (v.slack false) v.upper) (coordinateDirection (v.slack false) v.lower) =
        2*k*(1+k*x v.upper-g.value x 0)
    simp only [GateVariables.slack, Bool.false_eq_true, ↓reduceIte] at left right out ⊢
    simp [gateDerivative, AffineGate.linear, coordinateDirection, left, right, out, Ne.symm upperLower]
  · change gateDerivative k (g.value x 0) (x v.output) (x v.upper) (x v.lower)
      (g.linear (coordinateDirection (v.slack true))) (coordinateDirection (v.slack true) v.output)
        (coordinateDirection (v.slack true) v.upper) (coordinateDirection (v.slack true) v.lower) =
        2*k*(k*x v.lower+g.value x 0)
    simp only [GateVariables.slack, ↓reduceIte] at left right out ⊢
    simp [gateDerivative, AffineGate.linear, coordinateDirection, left, right, out, upperLower]

theorem penaltyDerivative_slack (n i : Nat) (gates : List AffineGate) (x : Nat → Rat)
    (side : Bool) (k decay weight : Rat) (iLo : 2 ≤ i) (endAt : i+gates.length ≤ n)
    (ready : CircuitReady i gates) (j : Nat) (index : j < gates.length) :
    let v := gateVariables n (i+j)
    let a := gates[j].value x 0
    penaltyDerivative n k decay x (coordinateDirection (v.slack side)) i weight gates =
      (weight*decay^j) * (if side then 2*k*(k*x v.lower+a) else 2*k*(1+k*x v.upper-a)) := by
  induction gates generalizing i weight j with
  | nil => simp at index
  | cons g gs ih =>
    obtain ⟨head, tail⟩ := ready
    have inside : i < n := by simp only [List.length_cons] at endAt; omega
    have room : i+1+gs.length ≤ n := by simp only [List.length_cons] at endAt; omega
    cases j with
    | zero =>
      have here := slack_at_head n i g k x side inside head
      have rest := slack_before_tail n (i+1) i gs (by omega) iLo (by omega) room tail side k decay (weight*decay) x
      simp only [List.getElem_cons_zero, penaltyDerivative, here, rest, add_zero,
        pow_zero, mul_one]
    | succ j =>
      have off := slack_not_used n i (i+(j+1)) g k x side iLo (by omega) inside (by omega) head
      have rest := ih (i+1) (weight*decay) (by omega) room tail j (by simpa using index)
      have same : i+1+j = i+(j+1) := by omega
      rw [same] at rest
      simp only [penaltyDerivative, off, mul_zero, zero_add, List.getElem_cons_succ, rest, pow_succ]
      ring

/-- At an accepted KKT point of the compiled quadratic, the slack
variables clip each gate input exactly. -/
theorem buildQuadratic_slacks (gates : List AffineGate) (k decay : Rational) (p : List Rational)
    (ready : CircuitReady 2 gates) (kDen : 0 < k.denominator) (decayDen : 0 < decay.denominator)
    (kPos : 0 < k.toRat) (decayPos : 0 < decay.toRat)
    (accepted : IsSolution (buildQuadratic gates k decay) (.point p))
    (j : Nat) (inside : j < gates.length)
    (inputBound : |gates[j].value (fun i => (RationalCircuit.read p i).toRat) 0| ≤ k.toRat) :
    let x := fun i => (RationalCircuit.read p i).toRat
    let v := gateVariables (gates.length+2) (2+j)
    let a := gates[j].value x 0
    k.toRat*x v.upper = max 0 (a-1) ∧
      k.toRat*x v.lower = max 0 (-a) ∧
      a-k.toRat*x v.upper+k.toRat*x v.lower = clip a := by
  let x := fun i => (RationalCircuit.read p i).toRat
  let n := gates.length+2
  let v := gateVariables n (2+j)
  let a := gates[j].value x 0
  have facts := (isSolution_point_iff _ _).mp accepted
  have pWidth := facts.2.1.trans (buildQuadratic_width gates k decay)
  have slackInside (side : Bool) : v.slack side < p.length := by
    rw [pWidth]
    cases side <;> simp only [v, n, gateVariables, GateVariables.slack, Bool.false_eq_true, ↓reduceIte] <;> omega
  have atSlack (side : Bool) : 0 ≤ x (v.slack side) ∧ x (v.slack side) ≤ 1 ∧
      CoordinateKKT (x (v.slack side))
        (if side then 2*k.toRat*(k.toRat*x v.lower+a)
          else 2*k.toRat*(1+k.toRat*x v.upper-a)) := by
    obtain ⟨_, low, high, kkt⟩ := facts.2.2.1 _ (slackInside side)
    change CoordinateKKT (x (v.slack side)) ((buildQuadratic gates k decay).gradient x (v.slack side)) at kkt
    rw [buildQuadratic_gradient gates k decay x _ ready kDen decayDen] at kkt
    have derivative := penaltyDerivative_slack n 2 gates x side k.toRat decay.toRat 1
      (by decide) (by dsimp only [n]; omega) ready j inside
    change penaltyDerivative n k.toRat decay.toRat x (coordinateDirection (v.slack side)) 2 1 gates =
      (1*decay.toRat^j) * (if side then 2*k.toRat*(k.toRat*x v.lower+a)
        else 2*k.toRat*(1+k.toRat*x v.upper-a)) at derivative
    change CoordinateKKT (x (v.slack side))
      (penaltyDerivative n k.toRat decay.toRat x (coordinateDirection (v.slack side)) 2 1 gates) at kkt
    rw [derivative, one_mul] at kkt
    exact ⟨low, high, (coordinateKKT_pos_scale _ _ _ (pow_pos decayPos j)).mp kkt⟩
  obtain ⟨uLower,uUpper,uKKT⟩ := atSlack false
  obtain ⟨vLower,vUpper,vKKT⟩ := atSlack true
  exact auxiliary_clipping k.toRat a (x v.upper) (x v.lower) kPos
    (abs_le.mp inputBound).1 (abs_le.mp inputBound).2 uLower uUpper vLower vUpper uKKT vKKT

end TFNP.QuadraticKKT.Backpropagation
