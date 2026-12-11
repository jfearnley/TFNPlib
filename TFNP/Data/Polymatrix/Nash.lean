import TFNP.Data.Polymatrix.Profiles

/-!
# Approximate Nash equilibria in polymatrix games

Compare the gain from every pure deviation with the expected payoff of the
player's current mixed strategy. At zero tolerance, a well-supported profile
satisfies this condition for every nonnegative approximation tolerance.
-/

namespace TFNP.Polymatrix

/-- Expected payoff before a unilateral deviation. -/
def Game.expectedPayoff (g : Game) (p : Nat → Nat → Rat) (i : Nat) : Rat :=
  ((List.range (g.actionCount i)).map fun a => p i a * g.actionPayoff p i a).sum

def Game.ApproximateNash (g : Game) (ε : Rat) (p : Nat → Nat → Rat) : Prop :=
  ∀ i < g.actions.length, ∀ a < g.actionCount i,
    g.actionPayoff p i a - g.expectedPayoff p i ≤ ε

private theorem weightedLowerBound {α : Type} (xs : List α) (p u : α → Rat) (v : Rat)
    (h : ∀ a ∈ xs, 0 ≤ p a ∧ (0 < p a → v ≤ u a)) :
    (xs.map p).sum * v ≤ (xs.map fun a => p a * u a).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have head := h a (List.mem_cons_self ..)
    have tail := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    have bound : p a * v ≤ p a * u a := by
      rcases eq_or_lt_of_le head.1 with zero | positive
      · simp [← zero]
      · exact mul_le_mul_of_nonneg_left (head.2 positive) head.1
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add bound tail

theorem Game.approximateNash_of_exactWellSupported (g : Game) (p : Nat → Nat → Rat)
    {ε : Rat} (nonnegative : 0 ≤ ε) (mixed : g.MixedProfile p)
    (supported : g.WellSupported 0 p) : g.ApproximateNash ε p := by
  intro i hi b hb
  have bound := weightedLowerBound (List.range (g.actionCount i)) (p i)
    (g.actionPayoff p i) (g.actionPayoff p i b) (by
      intro a ha
      have inside := List.mem_range.mp ha
      exact ⟨(mixed i hi).1 a inside, fun positive =>
        sub_nonpos.mp (supported i hi a inside b hb positive)⟩)
  rw [(mixed i hi).2, one_mul] at bound
  exact (sub_nonpos.mpr bound).trans nonnegative

private def expectedPayoffRaw (g : Game) (p : Profile) (i : Nat) : Rational :=
  sumRaw ((List.range (g.actionCount i)).map fun a =>
    (p.prob i a).mulRaw (g.actionPayoffRaw p i a))

private theorem expectedPayoffRaw_spec (g : Game) (p : Profile) (i : Nat)
    (valid : g.valid = true) (mixed : checkMixedProfile g p = true) :
    0 < (expectedPayoffRaw g p i).denominator ∧
      (expectedPayoffRaw g p i).toRat = g.expectedPayoff p.toRat i := by
  have probabilities := checkMixedProfile_probabilities g p mixed
  have den (a : Nat) : 0 < (p.prob i a).denominator :=
    (probabilityAt_unit (p.row i) (probabilities i) a).1
  obtain ⟨positive, value⟩ := sumRaw_spec
    ((List.range (g.actionCount i)).map fun a =>
      (p.prob i a).mulRaw (g.actionPayoffRaw p i a)) (by
        intro q hq
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
        exact Rational.mulRaw_pos (den a)
          (g.actionPayoffRaw_spec p i a valid (List.mem_range.mp ha) probabilities).1)
  refine ⟨positive, ?_⟩
  rw [expectedPayoffRaw, value, Game.expectedPayoff, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply, Rational.mulRaw_toRat, Profile.toRat,
    (g.actionPayoffRaw_spec p i a valid (List.mem_range.mp ha) probabilities).2]

def checkApproximateNash (ε : Rational) (g : Game) (p : Profile) : Bool :=
  checkMixedProfile g p &&
    (List.range g.actions.length).all fun i =>
      let earned := expectedPayoffRaw g p i
      (List.range (g.actionCount i)).all fun a =>
        ((g.actionPayoffRaw p i a).subRaw earned).le ε

theorem checkApproximateNash_iff (ε : Rational) (g : Game) (p : Profile)
    (valid : g.valid = true) (den : 0 < ε.denominator) :
    checkApproximateNash ε g p = true ↔
      checkMixedProfile g p = true ∧ g.ApproximateNash ε.toRat p.toRat := by
  simp only [checkApproximateNash, Bool.and_eq_true]
  apply and_congr_right
  intro mixed
  simp only [List.all_eq_true, List.mem_range, Game.ApproximateNash]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  have earned := expectedPayoffRaw_spec g p i valid mixed
  have deviation := g.actionPayoffRaw_spec p i a valid ha (checkMixedProfile_probabilities g p mixed)
  rw [Rational.le_iff_of_pos (Rational.subRaw_pos deviation.1 earned.1) den,
    Rational.subRaw_toRat deviation.1 earned.1, deviation.2, earned.2]

end TFNP.Polymatrix
