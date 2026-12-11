import TFNP.Data.Polymatrix.Nash

/-!
# Converting approximate Nash equilibria to well-supported equilibria

Move the mass on actions that are more than `ε / 2` below a best response
to that best response. In a two-player game with payoffs in `[0, 1]`, an
`(ε² / 8)`-Nash equilibrium loses at most `ε / 4` mass per player. Each
pure payoff then moves by at most `ε / 4`, so the remaining support is
within `ε` of every deviation.

See Batziou, Fearnley, Ghosh and Savani,
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2),
Lemma 1.
-/

namespace TFNP.Polymatrix

namespace NashConversion

open scoped BigOperators

private theorem sum_range (n : Nat) (f : Nat → Rat) :
    ((List.range n).map f).sum = ∑ a ∈ Finset.range n, f a := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]

/-- The old probability retained at each action within half the tolerance. -/
def keptWeight (ε : Rat) (p u : Nat → Rat) (best a : Nat) : Rat :=
  if u best - u a ≤ ε / 2 then p a else 0

/-- The old probability removed from each action outside half the tolerance. -/
def discardedWeight (ε : Rat) (p u : Nat → Rat) (best a : Nat) : Rat :=
  if u best - u a ≤ ε / 2 then 0 else p a

def discardedMass (ε : Rat) (n : Nat) (p u : Nat → Rat) (best : Nat) : Rat :=
  ((List.range n).map (discardedWeight ε p u best)).sum

def moveMass (ε : Rat) (n : Nat) (p u : Nat → Rat) (best a : Nat) : Rat :=
  keptWeight ε p u best a + if a = best then discardedMass ε n p u best else 0

private theorem split_weight (ε : Rat) (p u : Nat → Rat) (best a : Nat) :
    keptWeight ε p u best a + discardedWeight ε p u best a = p a := by
  by_cases good : u best - u a ≤ ε / 2 <;> simp [keptWeight, discardedWeight, good]

private theorem kept_nonneg {ε : Rat} {p u : Nat → Rat} {best a : Nat}
    (nonneg : 0 ≤ p a) : 0 ≤ keptWeight ε p u best a := by
  unfold keptWeight
  split <;> simp_all

private theorem discarded_nonneg {ε : Rat} {p u : Nat → Rat} {best a : Nat}
    (nonneg : 0 ≤ p a) : 0 ≤ discardedWeight ε p u best a := by
  unfold discardedWeight
  split <;> simp_all

private theorem discardedMass_nonneg {ε : Rat} {n : Nat} {p u : Nat → Rat} {best : Nat}
    (nonneg : ∀ a < n, 0 ≤ p a) : 0 ≤ discardedMass ε n p u best := by
  rw [discardedMass, sum_range]
  exact Finset.sum_nonneg fun a ha => discarded_nonneg (nonneg a (Finset.mem_range.mp ha))

private theorem moveMass_mixed {ε : Rat} {n : Nat} {p u : Nat → Rat} {best : Nat}
    (inside : best < n) (nonneg : ∀ a < n, 0 ≤ p a)
    (total : ((List.range n).map p).sum = 1) :
    (∀ a < n, 0 ≤ moveMass ε n p u best a) ∧
      ((List.range n).map (moveMass ε n p u best)).sum = 1 := by
  refine ⟨fun a ha => add_nonneg (kept_nonneg (nonneg a ha)) ?_, ?_⟩
  · split <;> first | exact discardedMass_nonneg nonneg | exact le_rfl
  · rw [sum_range]
    simp only [moveMass, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr inside), discardedMass, sum_range]
    rw [← Finset.sum_add_distrib, ← sum_range]
    simpa only [split_weight] using total

private theorem good_of_moveMass_pos {ε : Rat} {n : Nat} {p u : Nat → Rat} {best a : Nat}
    (positive : 0 < ε) (inSupport : 0 < moveMass ε n p u best a) :
    u best - u a ≤ ε / 2 := by
  by_contra! bad
  have different : a ≠ best := by
    intro eq
    subst a
    linarith
  simp [moveMass, keptWeight, not_le.mpr bad, different] at inSupport

private theorem discardedMass_le {ε : Rat} {n : Nat} {p u : Nat → Rat} {best : Nat}
    (positive : 0 < ε) (nonneg : ∀ a < n, 0 ≤ p a)
    (total : ((List.range n).map p).sum = 1)
    (maximal : ∀ a < n, u a ≤ u best)
    (regret : u best - ((List.range n).map (fun a => p a * u a)).sum ≤ ε ^ 2 / 8) :
    discardedMass ε n p u best ≤ ε / 4 := by
  rw [sum_range] at regret total
  have priced : discardedMass ε n p u best * (ε / 2) ≤ ε ^ 2 / 8 := by
    calc
      _ = ∑ a ∈ Finset.range n, discardedWeight ε p u best a * (ε / 2) := by
        rw [discardedMass, sum_range, Finset.sum_mul]
      _ ≤ ∑ a ∈ Finset.range n, p a * (u best - u a) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' := Finset.mem_range.mp ha
        unfold discardedWeight
        split
        · rw [zero_mul]
          exact mul_nonneg (nonneg a ha') (sub_nonneg.mpr (maximal a ha'))
        · rename_i bad
          exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge bad)) (nonneg a ha')
      _ = u best - ∑ a ∈ Finset.range n, p a * u a := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul]
      _ ≤ ε ^ 2 / 8 := regret
  apply le_of_mul_le_mul_right _ (by linarith : 0 < ε / 2)
  calc
    _ ≤ ε ^ 2 / 8 := priced
    _ = ε / 4 * (ε / 2) := by ring

private theorem payoff_change {ε : Rat} {n : Nat} {p u v : Nat → Rat} {best : Nat}
    (inside : best < n) (nonneg : ∀ a < n, 0 ≤ p a)
    (unit : ∀ a < n, 0 ≤ v a ∧ v a ≤ 1) :
    |((List.range n).map (fun a => moveMass ε n p u best a * v a)).sum -
      ((List.range n).map (fun a => p a * v a)).sum| ≤ discardedMass ε n p u best := by
  rw [sum_range, sum_range]
  have old :
      (∑ a ∈ Finset.range n, p a * v a) =
        (∑ a ∈ Finset.range n, keptWeight ε p u best a * v a) +
        (∑ a ∈ Finset.range n, discardedWeight ε p u best a * v a) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← add_mul, split_weight]
  have moved :
      (∑ a ∈ Finset.range n, moveMass ε n p u best a * v a) =
        (∑ a ∈ Finset.range n, keptWeight ε p u best a * v a) +
        discardedMass ε n p u best * v best := by
    have term (a : Nat) :
        moveMass ε n p u best a * v a = keptWeight ε p u best a * v a +
          if a = best then discardedMass ε n p u best * v a else 0 := by
      by_cases eq : a = best <;> simp [moveMass, add_mul, eq]
    simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.mpr inside)]
  rw [old, moved, add_sub_add_left_eq_sub, abs_le]
  have dNonneg (a : Nat) (ha : a ∈ Finset.range n) :
      0 ≤ discardedWeight ε p u best a := discarded_nonneg (nonneg a (Finset.mem_range.mp ha))
  have oldNonneg : 0 ≤ ∑ a ∈ Finset.range n, discardedWeight ε p u best a * v a :=
    Finset.sum_nonneg fun a ha => mul_nonneg (dNonneg a ha) (unit a (Finset.mem_range.mp ha)).1
  have oldUpper : (∑ a ∈ Finset.range n, discardedWeight ε p u best a * v a) ≤
      discardedMass ε n p u best := by
    rw [discardedMass, sum_range]
    apply Finset.sum_le_sum
    intro a ha
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (unit a (Finset.mem_range.mp ha)).2
      (dNonneg a ha)
  have newNonneg : 0 ≤ discardedMass ε n p u best * v best :=
    mul_nonneg (discardedMass_nonneg nonneg) (unit best inside).1
  have newUpper : discardedMass ε n p u best * v best ≤ discardedMass ε n p u best := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (unit best inside).2 (discardedMass_nonneg nonneg)
  exact ⟨by linarith, by linarith⟩

/-- Reallocate each player's discarded mass using payoffs against the original profile. -/
def convert (g : Game) (ε : Rat) (p : Nat → Nat → Rat) (best : Nat → Nat) : Nat → Nat → Rat :=
  fun i => moveMass ε (g.actionCount i) (p i) (g.actionPayoff p i) (best i)

/-- The mathematical conversion used to recover a well-supported equilibrium from an
approximate one. The two payoff matrices use the owner's action as their first index. -/
theorem convert_correct (g : Game) (e : Edge)
    (two : g.actions.length = 2) (edges : g.edges = [e]) (left : e.left = 0) (right : e.right = 1)
    (boundedLeft : ∀ a < g.actionCount 0, ∀ b < g.actionCount 1,
      0 ≤ (e.leftPayoff.entry a b).toRat ∧ (e.leftPayoff.entry a b).toRat ≤ 1)
    (boundedRight : ∀ a < g.actionCount 1, ∀ b < g.actionCount 0,
      0 ≤ (e.rightPayoff.entry a b).toRat ∧ (e.rightPayoff.entry a b).toRat ≤ 1)
    (ε : Rat) (positive : 0 < ε) (p : Nat → Nat → Rat) (best : Nat → Nat)
    (inside : ∀ i < g.actions.length, best i < g.actionCount i)
    (maximal : ∀ i < g.actions.length, ∀ a < g.actionCount i, g.actionPayoff p i a ≤ g.actionPayoff p i (best i))
    (mixed : g.MixedProfile p) (approximate : g.ApproximateNash (ε ^ 2 / 8) p) :
    g.MixedProfile (convert g ε p best) ∧ g.WellSupported ε (convert g ε p best) := by
  have mass (i : Nat) (hi : i < g.actions.length) :
      discardedMass ε (g.actionCount i) (p i) (g.actionPayoff p i) (best i) ≤ ε / 4 :=
    discardedMass_le positive (mixed i hi).1 (mixed i hi).2 (maximal i hi)
      (approximate i hi (best i) (inside i hi))
  have perturb (i : Nat) (hi : i < g.actions.length) (a : Nat) (ha : a < g.actionCount i) :
      |g.actionPayoff (convert g ε p best) i a - g.actionPayoff p i a| ≤ ε / 4 := by
    have h0 : 0 < g.actions.length := by omega
    have h1 : 1 < g.actions.length := by omega
    have player : i = 0 ∨ i = 1 := by omega
    rcases player with rfl | rfl
    · simp only [Game.actionPayoff, edges, Edge.actionPayoff, left, right, beq_self_eq_true,
        ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        PayoffMatrix.expected, convert]
      exact (payoff_change (inside 1 h1) (mixed 1 h1).1 (fun b hb => boundedLeft a ha b hb)).trans (mass 1 h1)
    · simp only [Game.actionPayoff, edges, Edge.actionPayoff, left, right, show (1 == 0) = false by decide,
        beq_self_eq_true, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, PayoffMatrix.expected, convert]
      exact (payoff_change (inside 0 h0) (mixed 0 h0).1 (fun b hb => boundedRight a ha b hb)).trans (mass 0 h0)
  refine ⟨fun i hi => moveMass_mixed (inside i hi) (mixed i hi).1 (mixed i hi).2, ?_⟩
  intro i hi a ha b hb supported
  have good := good_of_moveMass_pos positive supported
  have ub := maximal i hi b hb
  have aChange := (abs_le.mp (perturb i hi a ha)).1
  have bChange := (abs_le.mp (perturb i hi b hb)).2
  linarith

end NashConversion

end TFNP.Polymatrix
