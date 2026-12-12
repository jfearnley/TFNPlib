import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BackwardEquations
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OutputDerivative
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SlackDerivative
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BoundaryPerturbation

/-!
# Equations on a circuit at an accepted quadratic KKT point

Each output is a clipped affine input with a shift contributed by the
later penalties. The two slack variables recover the unshifted clipping.
-/

namespace TFNP.QuadraticKKT.Backpropagation

def AffineGate.coefficientSize (g : AffineGate) : Rat :=
  |g.leftWeight.toRat| + |g.rightWeight.toRat|

def ClippingEquations (n : Nat) (k decay : Rat) (x : Nat → Rat)
    (i : Nat) (weight : Rat) (gates : List AffineGate) : Prop :=
  ∀ j (inside : j < gates.length),
    let g := gates[j]
    let v := gateVariables n (i+j)
    let a := g.value x 0
    let scale := weight*decay^j
    let r := continuationDerivative n k decay x (i+j) scale (gates.drop (j+1))
    a-k*x v.upper+k*x v.lower = clip a ∧
      x (i+j) = clip (a-r/(2*scale))

theorem ClippingEquations.head {n i : Nat} {k decay weight : Rat} {x : Nat → Rat}
    {g : AffineGate} {gs : List AffineGate}
    (equations : ClippingEquations n k decay x i weight (g :: gs)) :
    let v := gateVariables n i
    let a := g.value x 0
    a-k*x v.upper+k*x v.lower = clip a ∧
      x i = clip (a-continuationDerivative n k decay x i weight gs/(2*weight)) := by
  have here := equations 0 (by simp)
  dsimp only at here
  simpa only [List.getElem_cons_zero, Nat.add_zero, pow_zero, mul_one, List.drop_succ_cons,
    List.drop_zero] using here

theorem ClippingEquations.tail {n i : Nat} {k decay weight : Rat} {x : Nat → Rat}
    {g : AffineGate} {gs : List AffineGate}
    (equations : ClippingEquations n k decay x i weight (g :: gs)) :
    ClippingEquations n k decay x (i+1) (weight*decay) gs := by
  intro j inside
  have same : i+(j+1) = i+1+j := by omega
  have scale : weight*decay^(j+1) = (weight*decay)*decay^j := by rw [pow_succ]; ring
  have here := equations (j+1) (by simpa using inside)
  dsimp only at here
  simpa only [List.getElem_cons_succ, List.drop_succ_cons, same, scale] using here

private theorem CircuitReady.get {i : Nat} {gates : List AffineGate}
    (ready : CircuitReady i gates) (j : Nat) (inside : j < gates.length) :
    gates[j].ValidAt (i+j) := by
  induction gates generalizing i j with
  | nil => simp at inside
  | cons g gs ih =>
    cases j with
    | zero => simpa using ready.1
    | succ j =>
      have same : i+1+j = i+(j+1) := by omega
      simpa only [same, List.getElem_cons_succ] using ih ready.2 j (by simpa using inside)

theorem AffineGate.value_abs_le (g : AffineGate) (x : Nat → Rat)
    (left : |x g.left| ≤ 1) (right : |x g.right| ≤ 1) :
    |g.value x 0| ≤ g.coefficientSize + |g.bias.toRat| := by
  simp only [AffineGate.value, AffineGate.linear, add_zero, AffineGate.coefficientSize]
  apply (abs_add_le ..).trans
  apply add_le_add_left
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left left (abs_nonneg _)).trans_eq (mul_one _))
    ((mul_le_mul_of_nonneg_left right (abs_nonneg _)).trans_eq (mul_one _))

theorem buildQuadratic_clipping (gates : List AffineGate) (k decay : Rational) (p : List Rational)
    (ready : CircuitReady 2 gates) (kDen : 0 < k.denominator) (decayDen : 0 < decay.denominator)
    (kPos : 0 < k.toRat) (decayPos : 0 < decay.toRat)
    (coeff : ∀ g ∈ gates, g.coefficientSize + |g.bias.toRat| ≤ k.toRat)
    (accepted : IsSolution (buildQuadratic gates k decay) (.point p)) :
    ClippingEquations (gates.length+2) k.toRat decay.toRat
      (fun i => (RationalCircuit.read p i).toRat) 2 1 gates := by
  intro j inside
  let x := fun i => (RationalCircuit.read p i).toRat
  let g := gates[j]
  have valid := ready.get j inside
  have facts := (isSolution_point_iff _ _).mp accepted
  have width := facts.2.1.trans (buildQuadratic_width gates k decay)
  have box (l : Nat) (h : l < 2+j) : |x l| ≤ 1 := by
    obtain ⟨_, lo, hi, _⟩ := facts.2.2.1 _ (by omega : l < p.length)
    exact (abs_of_nonneg lo).trans_le hi
  have input := (g.value_abs_le x (box _ valid.1) (box _ valid.2.1)).trans
    (coeff g (List.getElem_mem inside))
  have slack := (buildQuadratic_slacks gates k decay p ready kDen decayDen kPos decayPos
    accepted j inside input).2.2
  have output := buildQuadratic_outputs gates k decay p ready kDen decayDen decayPos accepted j inside
  exact ⟨slack, by simpa only [one_mul, continuationDerivative] using output⟩

end TFNP.QuadraticKKT.Backpropagation
