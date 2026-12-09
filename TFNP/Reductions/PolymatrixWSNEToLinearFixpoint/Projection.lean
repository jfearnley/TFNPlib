import TFNP.Data.Polymatrix
import TFNP.Data.Polymatrix.Probability

/-!
# Simplex projection by a piecewise-linear threshold

Sort the scores in decreasing order. The projection subtracts the largest
of the prefix thresholds and clamps every coordinate below at zero.

## References

Duchi, Shalev-Shwartz, Singer and Chandra, Figure 1 of
[Efficient Projections onto the ℓ₁-Ball for Learning in High Dimensions](https://stanford.edu/~jduchi/projects/DuchiShSiCh08.pdf),
give the sorted simplex projection. Etessami and Yannakakis, Lemma 21 of
[On the Complexity of Nash Equilibria and Other Fixed Points](https://homepages.inf.ed.ac.uk/kousha/nash_focs07_full_j_spec_issue_sub.pdf),
use simplex projection after adding the pure-action payoffs.
-/

namespace TFNP.Polymatrix

/-- A candidate threshold computed from the first `k` sorted scores. -/
def prefixThreshold (sorted : List Rat) (k : Nat) : Rat := ((sorted.take k).sum - 1) / k

/-- Largest threshold among all nonempty prefixes of the sorted scores. -/
def projectionThreshold (sorted : List Rat) : Rat :=
  ((List.range' 1 sorted.length).map (prefixThreshold sorted)).max?.getD 0

private theorem prefixThreshold_specs (z : List Rat) (nonempty : z ≠ []) :
    ∃ k, 0 < k ∧ k ≤ z.length ∧ prefixThreshold z k = projectionThreshold z ∧
      ∀ j, 0 < j → j ≤ z.length → prefixThreshold z j ≤ projectionThreshold z := by
  let thresholds := (List.range' 1 z.length).map (prefixThreshold z)
  have n : 0 < z.length := List.length_pos_iff.mpr nonempty
  cases h : thresholds.max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp h
    have len := congrArg List.length empty
    simp only [thresholds, List.length_map, List.length_range', List.length_nil] at len
    omega
  | some τ =>
    obtain ⟨mem, dominates⟩ := List.max?_eq_some_iff.mp h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp mem
    have inRange := List.mem_range'_1.mp hk
    have result : projectionThreshold z = prefixThreshold z k := by
      change thresholds.max?.getD 0 = _
      rw [h, Option.getD_some]
    refine ⟨k, by omega, by omega, result.symm, fun j hj size => ?_⟩
    rw [result]
    exact dominates _ (List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩)

private theorem sum_sub_const (z : List Rat) (τ : Rat) :
    (z.map (· - τ)).sum = z.sum - (z.length : Rat) * τ := by
  induction z with
  | nil => simp
  | cons v rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Subtracting the largest prefix threshold from decreasing scores,
then clipping each entry at zero, gives total mass one. -/
theorem projectionThreshold_mass (z : List Rat) (ordered : z.Pairwise fun a b => b ≤ a) (nonempty : z ≠ []) :
    (z.map fun v => max 0 (v - projectionThreshold z)).sum = 1 := by
  let τ := projectionThreshold z
  obtain ⟨k, pos, within, reaches, bounds⟩ := prefixThreshold_specs z nonempty
  have castPos : 0 < (k : Rat) := by exact_mod_cast pos
  have exactPrefix : (z.take k).sum = 1 + (k : Rat) * τ := by
    have eq := (div_eq_iff castPos.ne').mp reaches
    change (z.take k).sum - 1 = τ * k at eq
    rw [mul_comm τ (k : Rat)] at eq
    linarith
  have allPrefixes (j : Nat) (hj : j ≤ z.length) : (z.take j).sum ≤ 1 + (j : Rat) * τ := by
    by_cases zero : j = 0
    · simp [zero]
    have positive : 0 < (j : Rat) := by exact_mod_cast Nat.pos_of_ne_zero zero
    have bound := (div_le_iff₀ positive).mp (bounds j (Nat.pos_of_ne_zero zero) hj)
    change (z.take j).sum - 1 ≤ τ * j at bound
    rw [mul_comm τ (j : Rat)] at bound
    linarith
  have decreasing {a b : Nat} (ha : a < z.length) (hb : b < z.length) (le : a ≤ b) : z[b] ≤ z[a] := by
    by_cases atSame : a = b
    · subst b
      exact le_rfl
    · exact ordered.rel_get_of_lt (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (by change a < b; omega)
  have lastInside : k - 1 < z.length := by omega
  have atLast : τ ≤ z[k - 1] := by
    have lower := allPrefixes (k - 1) (by omega)
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one, sub_mul, one_mul] at lower
    have split := List.sum_take_succ z (k - 1) lastInside
    rw [show k - 1 + 1 = k by omega, exactPrefix] at split
    linarith
  have atNext (hk : k < z.length) : z[k] ≤ τ := by
    have higher := allPrefixes (k + 1) (by omega)
    rw [List.sum_take_succ z k hk, exactPrefix, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at higher
    linarith
  have first : ((z.take k).map fun v => max 0 (v - τ)) = (z.take k).map (· - τ) := by
    apply List.map_congr_left
    intro v member
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp member
    have below : j < k := by simpa only [List.length_take, Nat.min_eq_left within] using hj
    rw [List.getElem_take]
    exact max_eq_right (sub_nonneg.mpr (atLast.trans (decreasing (by omega) lastInside (by omega))))
  have last : ∀ v ∈ z.drop k, max 0 (v - τ) = 0 := by
    intro v member
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp member
    rw [List.getElem_drop]
    have bound : k + j < z.length := by simp only [List.length_drop] at hj; omega
    exact max_eq_left (sub_nonpos.mpr ((decreasing (by omega) bound (by omega)).trans (atNext (by omega))))
  have zeroTail (vs : List Rat) (h : ∀ v ∈ vs, max 0 (v - τ) = 0) :
      (vs.map fun v => max 0 (v - τ)).sum = 0 := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons, List.sum_cons, h v (List.mem_cons_self ..), zero_add,
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
  change (z.map fun v => max 0 (v - τ)).sum = _
  calc
    _ = (((z.take k ++ z.drop k).map fun v => max 0 (v - τ))).sum := by rw [List.take_append_drop]
    _ = ((z.take k).map (· - τ)).sum := by
      rw [List.map_append, List.sum_append, first, zeroTail _ last, add_zero]
    _ = _ := by
      rw [sum_sub_const, List.length_take, Nat.min_eq_left within, exactPrefix]
      ring

/-- Apply the threshold for a sorted copy to the coordinates in their
original order. -/
def simplexProjection (sorted original : List Rat) : List Rat :=
  original.map fun v => max 0 (v - projectionThreshold sorted)

theorem simplexProjection_mass {sorted original : List Rat} (perm : sorted.Perm original)
    (ordered : sorted.Pairwise fun a b => b ≤ a) (nonempty : sorted ≠ []) :
    (simplexProjection sorted original).sum = 1 := by
  unfold simplexProjection
  rw [← (perm.map (fun v => max 0 (v - projectionThreshold sorted))).sum_eq]
  exact projectionThreshold_mass sorted ordered nonempty

private theorem entry_le_sum (xs : List Rat) (nonnegative : ∀ u ∈ xs, 0 ≤ u) {v : Rat} (h : v ∈ xs) :
    v ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons u rest ih =>
    have tail (w : Rat) (hw : w ∈ rest) : 0 ≤ w := nonnegative w (List.mem_cons_of_mem _ hw)
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | later
    · exact le_add_of_nonneg_right (List.sum_nonneg tail)
    · exact (ih tail later).trans (le_add_of_nonneg_left (nonnegative u (List.mem_cons_self ..)))

theorem simplexProjection_unit {sorted original : List Rat} (perm : sorted.Perm original)
    (ordered : sorted.Pairwise fun a b => b ≤ a) (nonempty : sorted ≠ []) :
    ∀ v ∈ simplexProjection sorted original, InUnit v := by
  have nonnegative (v : Rat) (mem : v ∈ simplexProjection sorted original) : 0 ≤ v := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp mem
    exact le_max_left ..
  intro v mem
  have upper := entry_le_sum (simplexProjection sorted original) nonnegative mem
  rw [simplexProjection_mass perm ordered nonempty] at upper
  exact ⟨nonnegative v mem, upper⟩

theorem projectionThreshold_eq_zero (z : List Rat) (nonnegative : ∀ v ∈ z, 0 ≤ v)
    (mass : z.sum = 1) : projectionThreshold z = 0 := by
  have nonempty : z ≠ [] := by
    rintro rfl
    simp at mass
  have n : 0 < z.length := List.length_pos_iff.mpr nonempty
  obtain ⟨k, pos, _, reaches, bounds⟩ := prefixThreshold_specs z nonempty
  have lower := bounds z.length n (Nat.le_refl _)
  simp only [prefixThreshold, List.take_length, mass, sub_self, zero_div] at lower
  have rest : 0 ≤ (z.drop k).sum := List.sum_nonneg (fun v hv => nonnegative v (List.mem_of_mem_drop hv))
  have split := congrArg List.sum (List.take_append_drop k z)
  rw [List.sum_append, mass] at split
  have castPos : 0 < (k : Rat) := by exact_mod_cast pos
  have upper : prefixThreshold z k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) castPos.le
  exact le_antisymm (reaches ▸ upper) lower

theorem simplexProjection_eq_self {sorted original : List Rat} (perm : sorted.Perm original)
    (nonnegative : ∀ v ∈ original, 0 ≤ v) (mass : original.sum = 1) :
    simplexProjection sorted original = original := by
  have zero := projectionThreshold_eq_zero sorted (fun v hv => nonnegative v (perm.mem_iff.mp hv))
    (perm.sum_eq.trans mass)
  unfold simplexProjection
  simp only [zero, sub_zero]
  calc
    _ = original.map id := List.map_congr_left (fun v hv => max_eq_right (nonnegative v hv))
    _ = original := List.map_id _

/-- At a fixed point of the projected payoff update, every supported
strategy has maximal payoff. -/
theorem Game.wellSupported_of_threshold_fixed (g : Game) (p : Nat → Nat → Rat) {ε : Rat}
    (nonnegative : 0 ≤ ε)
    (fixed : ∀ i < g.actions.length, ∃ τ : Rat, ∀ a < g.actionCount i,
      max 0 (p i a + g.actionPayoff p i a - τ) = p i a) : g.WellSupported ε p := by
  intro i hi a ha b hb support
  obtain ⟨τ, update⟩ := fixed i hi
  have bound (j : Nat) (hj : j < g.actionCount i) : g.actionPayoff p i j ≤ τ := by
    have h := le_max_right 0 (p i j + g.actionPayoff p i j - τ)
    rw [update j hj] at h
    linarith
  have top : g.actionPayoff p i a = τ := by
    have h := update a ha
    have inside : 0 ≤ p i a + g.actionPayoff p i a - τ := by
      by_contra below
      rw [max_eq_left (le_of_not_ge below)] at h
      exact support.ne' h.symm
    rw [max_eq_right inside] at h
    linarith
  rw [top]
  exact (sub_nonpos.mpr (bound b hb)).trans nonnegative

end TFNP.Polymatrix
