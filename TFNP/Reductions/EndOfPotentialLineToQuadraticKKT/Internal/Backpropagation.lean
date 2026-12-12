import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BranchRealization

/-!
# Backpropagation at an exact quadratic KKT point

A direction feasible in the two input coordinates cannot strictly
decrease the output of every bounded perturbation of the clipped
circuit. This is the form of the backpropagation lemma used to recover
an EndOfPotentialLine answer.
-/

namespace TFNP.QuadraticKKT.Backpropagation

def FeasibleDirection (x d : Nat → Rat) : Prop :=
  ∀ i < 2, (d i < 0 → 0 < x i) ∧ (0 < d i → x i < 1)

def UniformDescent (gates : List AffineGate) (radius : Rat) (x d : Nat → Rat) : Prop :=
  ∀ gs : List (AffineGate × Rat), gs.map Prod.fst = gates →
    (∀ g ∈ gs, |g.2| ≤ radius) →
    ∃ e > 0, ∀ t, 0 < t → t ≤ e →
      runClipped gs 2 (trajectory x d t) (gates.length+1) <
        runClipped gs 2 x (gates.length+1)

private theorem derivative_mul_nonneg (x d gradient : Rat) (kkt : CoordinateKKT x gradient)
    (feasible : (d < 0 → 0 < x) ∧ (0 < d → x < 1)) : 0 ≤ gradient*d := by
  rcases lt_trichotomy d 0 with negative | zero | positive
  · exact mul_nonneg_of_nonpos_of_nonpos (kkt.1 (feasible.1 negative)) negative.le
  · simp [zero]
  · exact mul_nonneg (kkt.2 (feasible.2 positive)) positive.le

/-- The two coordinates of every accepted quadratic KKT point admit no
feasible direction of strict descent common to all small perturbations. -/
theorem buildQuadratic_no_uniform_descent (gates : List AffineGate) (k decay : Rational)
    (ready : CircuitReady 2 gates) (kDen : 0 < k.denominator) (decayDen : 0 < decay.denominator)
    (kPos : 0 < k.toRat) (decayPos : 0 < decay.toRat)
    (coeff : ∀ g ∈ gates, g.coefficientSize + |g.bias.toRat| ≤ k.toRat)
    (geom : decay.toRat*(1+k.toRat) ≤ 1) (small : 7*decay.toRat < 1)
    (scale : 6*k.toRat*(decay.toRat*(1+k.toRat)) ≤ 1)
    (p : List Rational) (accepted : IsSolution (buildQuadratic gates k decay) (.point p))
    (d : Nat → Rat) (feasible : FeasibleDirection (fun i => (RationalCircuit.read p i).toRat) d) :
    ¬ UniformDescent gates (4*decay.toRat) (fun i => (RationalCircuit.read p i).toRat) d := by
  intro descent
  let x := fun i => (RationalCircuit.read p i).toRat
  let n := 2+gates.length
  have clipping := buildQuadratic_clipping gates k decay p ready kDen decayDen kPos decayPos coeff accepted
  have coeffBound (g : AffineGate) (mem : g ∈ gates) : g.coefficientSize ≤ k.toRat :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (coeff g mem)
  obtain ⟨ss,agrees,tracks,stable⟩ := stableStages_exists n 2 k.toRat decay.toRat 1 x gates rfl
    (by simpa only [n,Nat.add_comm] using clipping) coeffBound kPos decayPos zero_lt_one geom small
  let stages := ss.map PerturbedStage.slopeStage
  have branchNegative (dz : Nat → Rat) (branch : BranchSlope stages 2 d dz) :
      dz (n-1) < 0 := by
    have order : CircuitReady 2 (ss.map PerturbedStage.gate) := agrees.symm ▸ ready
    have close : ∀ j < 2, ss ≠ [] → |x j-x j| ≤ gateRadius k.toRat decay.toRat (ss.length-1)/k.toRat := by
      intro j _ _
      simp only [sub_self, abs_zero]
      exact div_nonneg (gateRadius_pos _ _ kPos decayPos _).le kPos.le
    obtain ⟨gs,gatesEq,bounded,e,positive,affine⟩ := realizeBranchSlope ss 2 x x d dz
      k.toRat decay.toRat kPos decayPos geom scale order stable close branch
    obtain ⟨r,rPos,lower⟩ := descent gs (gatesEq.trans agrees) bounded
    let t := min e r
    have tPos : 0 < t := lt_min positive rPos
    have value := lower t tPos (min_le_right _ _)
    have eq : n-1 = gates.length+1 := by dsimp only [n]; omega
    rw [← eq, affine t (by rw [abs_of_pos tPos]; exact min_le_left _ _), trajectory] at value
    by_contra! nonneg
    linarith only [value,mul_nonneg tPos.le nonneg]
  have meanNegative := meanSlope_lt stages 2 (n-1) d stable.probabilities 0 branchNegative
  have scaled := mul_neg_of_pos_of_neg (pow_pos decayPos gates.length) meanNegative
  have identity := penaltyDerivative_inputs gates stages k.toRat decay.toRat x d ready tracks
  rw [identity] at scaled
  have facts := (isSolution_point_iff _ _).mp accepted
  have width := facts.2.1.trans (buildQuadratic_width gates k decay)
  have inputDerivative (i : Nat) (inside : i < 2) :
      0 ≤ penaltyDerivative n k.toRat decay.toRat x (coordinateDirection i) 2 1 gates*d i := by
    obtain ⟨_,_,_,kkt⟩ := facts.2.2.1 i (by omega : i < p.length)
    change CoordinateKKT (x i) ((buildQuadratic gates k decay).gradient x i) at kkt
    rw [buildQuadratic_gradient gates k decay x i ready kDen decayDen] at kkt
    exact derivative_mul_nonneg (x i) (d i) _ (by simpa only [n,Nat.add_comm] using kkt) (feasible i inside)
  exact (not_lt_of_ge (add_nonneg (inputDerivative 0 (by decide)) (inputDerivative 1 (by decide)))) scaled

end TFNP.QuadraticKKT.Backpropagation
