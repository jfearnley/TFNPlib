import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.KKTEquations

/-!
# Perturbations that realize circuit backpropagation

Later penalties give a geometric bound on each output's shift. Choose
two stable regions at each gate so their mean slope reproduces the
derivative passed back by that gate.
-/

namespace TFNP.QuadraticKKT.Backpropagation

structure PerturbedStage where
  gate : AffineGate
  choice : PerturbationChoice

def PerturbedStage.slopeStage (s : PerturbedStage) : SlopeStage :=
  ⟨s.gate,s.choice.slopes⟩

def gateRadius (k decay : Rat) (remaining : Nat) : Rat :=
  decay*(decay*(1+k))^remaining

def StableStages (k decay : Rat) (x : Nat → Rat) : Nat → List PerturbedStage → Prop
  | _, [] => True
  | i, s :: ss =>
    let e := gateRadius k decay ss.length
    s.gate.coefficientSize ≤ k ∧ |s.choice.shift| ≤ 4*e ∧
      (0 ≤ s.choice.probability ∧ s.choice.probability ≤ 1) ∧
      s.choice.Stable (s.gate.value x 0) e ∧
      (∃ offset, |offset| ≤ e ∧ x i = clip (s.gate.value x 0 + offset)) ∧
      StableStages k decay x (i+1) ss

theorem PerturbationChoice.slopes_mean_bounds (c : PerturbationChoice)
    (probability : 0 ≤ c.probability ∧ c.probability ≤ 1) :
    0 ≤ c.slopes.mean ∧ c.slopes.mean ≤ 1 := by
  have interval (region : ClipRegion) : 0 ≤ region.slope ∧ region.slope ≤ 1 := by
    cases region <;> norm_num [ClipRegion.slope]
  have p := probability.1
  have q : 0 ≤ 1-c.probability := sub_nonneg.mpr probability.2
  change 0 ≤ c.probability*c.first.slope + (1-c.probability)*c.second.slope ∧
    c.probability*c.first.slope + (1-c.probability)*c.second.slope ≤ 1
  refine ⟨add_nonneg (mul_nonneg p (interval c.first).1) (mul_nonneg q (interval c.second).1), ?_⟩
  linarith only [mul_le_mul_of_nonneg_left (interval c.first).2 p,
    mul_le_mul_of_nonneg_left (interval c.second).2 q]

private theorem stableSlopeBounds (k decay : Rat) (x : Nat → Rat) (i : Nat) (ss : List PerturbedStage)
    (stable : StableStages k decay x i ss) :
    ∀ s ∈ ss.map PerturbedStage.slopeStage,
      (0 ≤ s.slopes.mean ∧ s.slopes.mean ≤ 1) ∧
        |s.gate.leftWeight.toRat|+|s.gate.rightWeight.toRat| ≤ k := by
  induction ss generalizing i with
  | nil => simp
  | cons s ss ih =>
    intro stage member
    rcases List.mem_cons.mp (show stage ∈ s.slopeStage :: ss.map PerturbedStage.slopeStage from member)
      with eq | tail
    · subst stage
      exact ⟨s.choice.slopes_mean_bounds stable.2.2.1,stable.1⟩
    · exact ih (i+1) stable.2.2.2.2.2 _ tail

theorem StableStages.probabilities {k decay : Rat} {x : Nat → Rat} {i : Nat}
    {ss : List PerturbedStage} (stable : StableStages k decay x i ss) :
    ∀ s ∈ ss.map PerturbedStage.slopeStage, 0 ≤ s.slopes.probability ∧ s.slopes.probability ≤ 1 := by
  induction ss generalizing i with
  | nil => simp
  | cons s ss ih =>
    intro stage member
    rcases List.mem_cons.mp (show stage ∈ s.slopeStage :: ss.map PerturbedStage.slopeStage from member)
      with eq | tail
    · subst stage
      exact stable.2.2.1
    · exact ih stable.2.2.2.2.2 _ tail

theorem gateRadius_pos (k decay : Rat) (kPos : 0 < k) (decayPos : 0 < decay) (m : Nat) :
    0 < gateRadius k decay m := by
  unfold gateRadius
  positivity

theorem gateRadius_le (k decay : Rat) (kPos : 0 < k) (decayPos : 0 < decay)
    (geometric : decay*(1+k) ≤ 1) (m : Nat) : gateRadius k decay m ≤ decay := by
  unfold gateRadius
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity : 0 ≤ decay*(1+k)) geometric) decayPos.le

/-- The continuation is bounded by the product of its remaining decay
weights and the maximum growth of the adjoint through those gates. -/
private theorem normalized_continuation_le (n i : Nat) (k decay weight : Rat) (x : Nat → Rat)
    (gs : List AffineGate) (ss : List PerturbedStage)
    (endAt : i+1+gs.length = n)
    (tracks : BackwardEquations n k decay x (i+1) (weight*decay) gs (ss.map PerturbedStage.slopeStage))
    (stable : StableStages k decay x (i+1) ss) (kPos : 0 < k) (decayPos : 0 < decay)
    (weightPos : 0 < weight) :
    |-(continuationDerivative n k decay x i weight gs/(2*weight))| ≤ gateRadius k decay gs.length := by
  have adjoint := continuationDerivative_abs_le n i k decay weight x gs
    (ss.map PerturbedStage.slopeStage) endAt tracks (by positivity)
    (stableSlopeBounds k decay x (i+1) ss stable)
  rw [abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2*weight)]
  apply (div_le_iff₀ (by positivity : 0 < 2*weight)).mpr
  have eq : (1+k)^gs.length*((weight*decay)*decay^gs.length) = weight*gateRadius k decay gs.length := by
    unfold gateRadius
    rw [mul_pow]
    ring
  rw [eq] at adjoint
  linarith only [adjoint, mul_nonneg weightPos.le (gateRadius_pos k decay kPos decayPos gs.length).le]

theorem stableStages_exists (n i : Nat) (k decay weight : Rat) (x : Nat → Rat)
    (gs : List AffineGate) (endAt : i+gs.length = n)
    (equations : ClippingEquations n k decay x i weight gs)
    (coeff : ∀ g ∈ gs, g.coefficientSize ≤ k)
    (kPos : 0 < k) (decayPos : 0 < decay) (weightPos : 0 < weight)
    (geometric : decay*(1+k) ≤ 1) (small : 7*decay < 1) :
    ∃ ss : List PerturbedStage, ss.map PerturbedStage.gate = gs ∧
      BackwardEquations n k decay x i weight gs (ss.map PerturbedStage.slopeStage) ∧
      StableStages k decay x i ss := by
  induction gs generalizing i weight with
  | nil => exact ⟨[],rfl,trivial,trivial⟩
  | cons g gs ih =>
    have tailEnd : i+1+gs.length = n := by simp only [List.length_cons] at endAt; omega
    obtain ⟨ss, agrees, tracks, stable⟩ := ih (i+1) (weight*decay) tailEnd equations.tail
      (fun s hs => coeff s (List.mem_cons_of_mem _ hs)) (mul_pos weightPos decayPos)
    have len := congrArg List.length agrees
    simp only [List.length_map] at len
    let a := g.value x 0
    let r := continuationDerivative n k decay x i weight gs
    let shift := -(r/(2*weight))
    let e := gateRadius k decay gs.length
    have shift_le : |shift| ≤ e :=
      normalized_continuation_le n i k decay weight x gs ss tailEnd tracks stable kPos decayPos weightPos
    have ePos : 0 < e := gateRadius_pos k decay kPos decayPos _
    have eSmall : 7*e < 1 := by have h := gateRadius_le k decay kPos decayPos geometric gs.length; linarith only [h,small]
    obtain ⟨choice,size,lo,hi,strict,secant⟩ := choose_perturbation a shift e ePos eSmall shift_le
    let v := gateVariables n i
    obtain ⟨slacks,output⟩ := equations.head
    have clipped : x i = clip (a+shift) := by simpa only [a,shift,r,sub_eq_add_neg] using output
    have residual : x i+k*x v.upper-k*x v.lower-g.value x 0 = x i-clip a := by
      rw [← slacks]
      dsimp only [a,v]
      ring
    have sent : weight*(-2*(x i+k*x v.upper-k*x v.lower-g.value x 0)) = r * choice.slopes.mean := by
      rw [residual,clipped,secant]
      dsimp only [shift]
      field_simp
    refine ⟨⟨g,choice⟩::ss, by simp [agrees], ⟨rfl,sent,tracks⟩, ?_⟩
    change g.coefficientSize ≤ k ∧ |choice.shift| ≤ 4*gateRadius k decay ss.length ∧
      (0 ≤ choice.probability ∧ choice.probability ≤ 1) ∧
      choice.Stable a (gateRadius k decay ss.length) ∧
      (∃ offset, |offset| ≤ gateRadius k decay ss.length ∧ x i = clip (a+offset)) ∧
      StableStages k decay x (i+1) ss
    rw [len]
    exact ⟨coeff g List.mem_cons_self,size,⟨lo,hi⟩,strict,⟨shift,shift_le,clipped⟩,stable⟩

end TFNP.QuadraticKKT.Backpropagation
