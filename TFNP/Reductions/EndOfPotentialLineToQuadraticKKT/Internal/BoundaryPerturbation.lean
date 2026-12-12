import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ClippedCircuit

/-!
# Realizing a clipping secant by two stable regions

Far from a breakpoint, both perturbed gates can use the same region.
Near a breakpoint, opposite perturbations put the gate on opposite
sides of it despite a bounded error in the incoming wires. A convex
combination of their slopes realizes the required secant.

## Reference

Fearnley, Goldberg, Hollender and Savani, Lemma 3.5 of
[The Complexity of Computing KKT Solutions of Quadratic Programs](https://arxiv.org/html/2311.13738v2#S3).
-/

namespace TFNP.QuadraticKKT.Backpropagation

structure PerturbationChoice where
  shift : Rat
  first : ClipRegion
  second : ClipRegion
  probability : Rat

def PerturbationChoice.slopes (choice : PerturbationChoice) : SlopeChoice :=
  ⟨choice.first.slope, choice.second.slope, choice.probability⟩

def PerturbationChoice.Stable (choice : PerturbationChoice) (a error : Rat) : Prop :=
  ∀ d, |d| ≤ error →
    choice.first.Holds (a + choice.shift + d) ∧ choice.second.Holds (a - choice.shift + d)

private theorem same_region_choice (region : ClipRegion) (a s e : Rat) (nonneg : 0 ≤ e)
    (secant : |s| ≤ e) (stays : ∀ d, |d| ≤ e → region.Holds (a+d)) :
    ∃ choice : PerturbationChoice, |choice.shift| ≤ 4*e ∧
      0 ≤ choice.probability ∧ choice.probability ≤ 1 ∧ choice.Stable a e ∧
      clip (a+s) - clip a = s*choice.slopes.mean := by
  refine ⟨⟨0,region,region,0⟩, ?_, le_rfl, zero_le_one, ?_, ?_⟩
  · change |(0 : Rat)| ≤ 4*e
    rw [abs_zero]
    positivity
  · intro d close
    exact ⟨by simpa using stays d close, by simpa using stays d close⟩
  · have atZero := stays 0 (by simpa using nonneg)
    have first : region.Holds a := by simpa using atZero
    have atStep : region.Holds (a+1*s) := by simpa using stays s secant
    have step := region.clip_step a s 1 first atStep
    simp only [one_mul] at step
    rw [step]
    simp only [PerturbationChoice.slopes,SlopeChoice.mean,zero_mul,sub_zero,one_mul,zero_add]
    ring

/-- Perturb one clipped affine gate. Every incoming error bounded by the
given radius keeps each of the selected branches in its strict region. -/
theorem choose_perturbation (a s e : Rat) (positive : 0 < e) (small : 7*e < 1)
    (secant : |s| ≤ e) :
    ∃ choice : PerturbationChoice, |choice.shift| ≤ 4*e ∧
      0 ≤ choice.probability ∧ choice.probability ≤ 1 ∧ choice.Stable a e ∧
      clip (a+s) - clip a = s*choice.slopes.mean := by
  obtain ⟨slope, lower, upper, slopeEq⟩ := clip_secant a s
  by_cases nearZero : |a| ≤ 2*e
  · refine ⟨⟨4*e,.interior,.below,slope⟩, ?_, lower, upper, ?_, ?_⟩
    · exact (abs_of_nonneg (by positivity : (0 : Rat) ≤ 4*e)).le
    · intro d close
      change (0 < a+4*e+d ∧ a+4*e+d < 1) ∧ a-4*e+d < 0
      obtain ⟨aLo,aHi⟩ := abs_le.mp nearZero
      obtain ⟨dLo,dHi⟩ := abs_le.mp close
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · simpa [PerturbationChoice.slopes, SlopeChoice.mean, ClipRegion.slope] using slopeEq
  by_cases nearOne : |a-1| ≤ 2*e
  · refine ⟨⟨-(4*e),.interior,.above,slope⟩, ?_, lower, upper, ?_, ?_⟩
    · rw [show |-(4*e)| = 4*e by rw [abs_neg, abs_of_pos (by positivity : (0 : Rat) < 4*e)]]
    · intro d close
      change (0 < a+(-(4*e))+d ∧ a+(-(4*e))+d < 1) ∧ 1 < a-(-(4*e))+d
      obtain ⟨aLo,aHi⟩ := abs_le.mp nearOne
      obtain ⟨dLo,dHi⟩ := abs_le.mp close
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · simpa [PerturbationChoice.slopes, SlopeChoice.mean, ClipRegion.slope] using slopeEq
  rcases lt_or_ge a 0 with below | nonneg
  · rw [abs_of_neg below] at nearZero
    apply same_region_choice .below a s e positive.le secant
    intro d close
    change a+d < 0
    linarith [(abs_le.mp close).2, lt_of_not_ge nearZero]
  · rw [abs_of_nonneg nonneg] at nearZero
    rcases le_or_gt a 1 with inside | above
    · rw [abs_of_nonpos (sub_nonpos.mpr inside)] at nearOne
      apply same_region_choice .interior a s e positive.le secant
      intro d close
      change 0 < a+d ∧ a+d < 1
      obtain ⟨dLo,dHi⟩ := abs_le.mp close
      exact ⟨by linarith [lt_of_not_ge nearZero], by linarith [lt_of_not_ge nearOne]⟩
    · rw [abs_of_pos (sub_pos.mpr above)] at nearOne
      apply same_region_choice .above a s e positive.le secant
      intro d close
      change 1 < a+d
      linarith [(abs_le.mp close).1, lt_of_not_ge nearOne]

private theorem clip_distance (a b : Rat) : |clip a - clip b| ≤ |a - b| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (clip_mono h)), abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub, neg_sub]
    exact clip_sub_le h
  · rw [abs_of_nonneg (sub_nonneg.mpr (clip_mono h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact clip_sub_le h

theorem AffineGate.input_error (g : AffineGate) (x y : Nat → Rat) (e : Rat)
    (left : |x g.left - y g.left| ≤ e) (right : |x g.right - y g.right| ≤ e) :
    |g.value x 0 - g.value y 0| ≤
      (|g.leftWeight.toRat| + |g.rightWeight.toRat|)*e := by
  have expansion : g.value x 0 - g.value y 0 =
      g.leftWeight.toRat * (x g.left-y g.left) +
        g.rightWeight.toRat * (x g.right-y g.right) := by
    unfold AffineGate.value AffineGate.linear
    ring
  rw [expansion, add_mul]
  apply (abs_add_le ..).trans
  simp only [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left left (abs_nonneg _))
    (mul_le_mul_of_nonneg_left right (abs_nonneg _))

/-- An error in the incoming wires and a shift of either sign change the
clipped output by at most the sum of their magnitudes and the secant step. -/
theorem perturbed_output_error (a s shift d e : Rat)
    (secant : |s| ≤ e) (size : |shift| ≤ 4*e) (incoming : |d| ≤ e) :
    |clip (a+shift+d) - clip (a+s)| ≤ 6*e := by
  apply (clip_distance _ _).trans
  rw [show a+shift+d-(a+s) = shift+d + (-s) by ring]
  have triangle := abs_add_le (shift+d) (-s)
  rw [abs_neg] at triangle
  have component := abs_add_le shift d
  linarith only [triangle, component, secant, size, incoming]

end TFNP.QuadraticKKT.Backpropagation
