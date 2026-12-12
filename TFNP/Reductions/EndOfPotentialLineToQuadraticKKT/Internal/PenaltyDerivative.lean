import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.QuadraticConstruction

/-! # The directional derivative of the assembled quadratic -/

namespace TFNP.QuadraticKKT.Backpropagation

/-- The linear term in the change of one gate penalty along a direction. -/
def gateDerivative (k a y u v da dy du dv : Rat) : Rat :=
  -2*(y+k*u-k*v-a)*da + 2*(y-a)*dy + 2*k*(1+k*u-a)*du + 2*k*(k*v+a)*dv

theorem gatePenalty_difference (k a y u v da dy du dv : Rat) :
    gatePenalty k (a+da) (y+dy) (u+du) (v+dv) -
      gatePenalty k (a-da) (y-dy) (u-du) (v-dv) =
        2*gateDerivative k a y u v da dy du dv := by
  unfold gatePenalty gateDerivative
  ring

def penaltyDerivative (endWire : Nat) (k decay : Rat) (x direction : Nat → Rat) :
    Nat → Rat → List AffineGate → Rat
  | i, weight, [] => weight*direction (i-1)
  | i, weight, g :: gs =>
    let v := gateVariables endWire i
    weight*gateDerivative k (g.value x 0) (x v.output) (x v.upper) (x v.lower)
      (g.linear direction) (direction v.output) (direction v.upper) (direction v.lower) +
        penaltyDerivative endWire k decay x direction (i+1) (weight*decay) gs

theorem penaltyValue_difference (endWire : Nat) (k decay : Rat) (x d : Nat → Rat)
    (i : Nat) (weight : Rat) (gs : List AffineGate) :
    penaltyValue endWire k decay (fun j => x j+d j) i weight gs -
      penaltyValue endWire k decay (fun j => x j-d j) i weight gs =
        2*penaltyDerivative endWire k decay x d i weight gs := by
  induction gs generalizing i weight with
  | nil => simp only [penaltyValue, penaltyDerivative]; ring
  | cons g gs ih =>
    have plus : g.value (fun j => x j+d j) 0 = g.value x 0 + g.linear d := by
      unfold AffineGate.value AffineGate.linear; ring
    have minus : g.value (fun j => x j-d j) 0 = g.value x 0 - g.linear d := by
      unfold AffineGate.value AffineGate.linear; ring
    let v := gateVariables endWire i
    have head := gatePenalty_difference k (g.value x 0) (x v.output) (x v.upper) (x v.lower)
      (g.linear d) (d v.output) (d v.upper) (d v.lower)
    simp only [penaltyValue, penaltyDerivative, plus, minus]
    exact (by
      have tail := ih (i+1) (weight*decay)
      linarith only [congrArg (weight*·) head, tail])

def coordinateDirection (axis : Nat) (j : Nat) : Rat := if j = axis then 1 else 0

/-- The verifier's gradient coordinate is exactly the corresponding
directional derivative of the weighted gate penalties. -/
theorem buildQuadratic_gradient (gs : List AffineGate) (k decay : Rational)
    (x : Nat → Rat) (axis : Nat) (valid : CircuitReady 2 gs)
    (kPos : 0 < k.denominator) (decayPos : 0 < decay.denominator) :
    (buildQuadratic gs k decay).gradient x axis =
      penaltyDerivative (gs.length+2) k.toRat decay.toRat x (coordinateDirection axis) 2 1 gs := by
  let d := coordinateDirection axis
  have plus : Function.update x axis (x axis+1) = fun j => x j+d j := by
    funext j
    by_cases eq : j = axis <;> simp [d, coordinateDirection, eq]
  have minus : Function.update x axis (x axis+(-1)) = fun j => x j-d j := by
    funext j
    by_cases eq : j = axis <;> simp [d, coordinateDirection, eq, sub_eq_add_neg]
  have p := buildQuadratic_objective gs k decay (fun j => x j+d j) valid kPos decayPos
  have m := buildQuadratic_objective gs k decay (fun j => x j-d j) valid kPos decayPos
  have dp := (buildQuadratic gs k decay).objective_update x axis 1
  have dm := (buildQuadratic gs k decay).objective_update x axis (-1)
  rw [plus] at dp
  rw [minus] at dm
  have difference := penaltyValue_difference (gs.length+2) k.toRat decay.toRat x d 2 1 gs
  linarith only [p,m,dp,dm,difference]

end TFNP.QuadraticKKT.Backpropagation
