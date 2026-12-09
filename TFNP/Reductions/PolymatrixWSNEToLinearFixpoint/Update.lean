import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.Projection

/-!
# The projected polymatrix payoff update

The update adds the payoff of each pure action to its current weight and
projects the resulting score vector to the player's simplex. The update
maps every input into the product of simplices. Its fixed points supply
exact equilibria.
-/

namespace TFNP.Polymatrix

private def scoreList (g : Game) (p : Nat → Nat → Rat) (i : Nat) : List Rat :=
  (List.range (g.actionCount i)).map fun a => p i a + g.actionPayoff p i a

private def sortedScores (scores : List Rat) : List Rat := scores.mergeSort fun a b => decide (b ≤ a)

private theorem sortedScores_perm (scores : List Rat) : (sortedScores scores).Perm scores :=
  List.mergeSort_perm ..

private theorem sortedScores_ordered (scores : List Rat) : (sortedScores scores).Pairwise fun a b => b ≤ a := by
  have ordered := List.pairwise_mergeSort (le := fun a b : Rat => decide (b ≤ a))
    (fun a b c ab bc => by simp only [decide_eq_true_eq] at ab bc ⊢; exact bc.trans ab)
    (fun a b => by
      rw [Bool.or_eq_true]
      exact (le_total b a).imp decide_eq_true decide_eq_true) scores
  exact ordered.imp (fun h => of_decide_eq_true h)

private def projectedScores (g : Game) (p : Nat → Nat → Rat) (i : Nat) : List Rat :=
  let scores := scoreList g p i
  simplexProjection (sortedScores scores) scores

def Game.projectedUpdate (g : Game) (p : Nat → Nat → Rat) (i a : Nat) : Rat :=
  (projectedScores g p i)[a]?.getD 0

theorem Game.projectedUpdate_with_sort (g : Game) (p : Nat → Nat → Rat) (i a : Nat) (sorted : List Rat)
    (perm : sorted.Perm ((List.range (g.actionCount i)).map fun b => p i b + g.actionPayoff p i b))
    (ordered : sorted.Pairwise fun x y => y ≤ x) :
    (simplexProjection sorted ((List.range (g.actionCount i)).map fun b => p i b + g.actionPayoff p i b))[a]?.getD 0 =
      g.projectedUpdate p i a := by
  let scores := scoreList g p i
  have same : sorted = sortedScores scores :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ le ge => le_antisymm ge le) ordered (sortedScores_ordered scores)
      (perm.trans (sortedScores_perm scores).symm)
  change (simplexProjection sorted scores)[a]?.getD 0 = (simplexProjection (sortedScores scores) scores)[a]?.getD 0
  rw [same]

private theorem projectedScores_length (g : Game) (p : Nat → Nat → Rat) (i : Nat) :
    (projectedScores g p i).length = g.actionCount i := by
  simp only [projectedScores, simplexProjection, scoreList, List.length_map, List.length_range]

theorem Game.actionCount_pos (g : Game) (valid : g.valid = true) {i : Nat}
    (hi : i < g.actions.length) : 0 < g.actionCount i := by
  simp only [Game.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
  simpa only [Game.actionCount, List.getElem?_eq_getElem hi, Option.getD_some] using
    valid.1 g.actions[i] (List.getElem_mem hi)

theorem Game.projectedUpdate_profile (g : Game) (valid : g.valid = true) (p : Nat → Nat → Rat) :
    ∀ i < g.actions.length, (∀ a < g.actionCount i, InUnit (g.projectedUpdate p i a)) ∧
      ((List.range (g.actionCount i)).map (g.projectedUpdate p i)).sum = 1 := by
  intro i hi
  let scores := scoreList g p i
  let row := projectedScores g p i
  have perm := sortedScores_perm scores
  have ordered := sortedScores_ordered scores
  have nonempty : sortedScores scores ≠ [] := by
    have len : (sortedScores scores).length = g.actionCount i := by
      rw [perm.length_eq]
      simp only [scores, scoreList, List.length_map, List.length_range]
    exact List.length_pos_iff.mp (len.symm ▸ g.actionCount_pos valid hi)
  have mass : row.sum = 1 := simplexProjection_mass perm ordered nonempty
  have shape : (List.range (g.actionCount i)).map (g.projectedUpdate p i) = row := by
    apply List.ext_getElem
    · simp only [row, List.length_map, List.length_range, projectedScores_length]
    · intro a _ ha
      simp only [List.getElem_map, List.getElem_range, Game.projectedUpdate, List.getElem?_eq_getElem ha,
        Option.getD_some, row]
  refine ⟨fun a ha => ?_, shape ▸ mass⟩
  have bound : a < row.length := (projectedScores_length g p i).symm ▸ ha
  have unit := simplexProjection_unit perm ordered nonempty row[a] (List.getElem_mem bound)
  change InUnit (row[a]?.getD 0)
  simpa only [List.getElem?_eq_getElem bound, Option.getD_some] using unit

theorem Game.projectedUpdate_mixed (g : Game) (valid : g.valid = true) (p : Nat → Nat → Rat) :
    g.MixedProfile (g.projectedUpdate p) := by
  intro i hi
  obtain ⟨unit, sum⟩ := g.projectedUpdate_profile valid p i hi
  exact ⟨fun a ha => (unit a ha).1, sum⟩

/-- Fixed points of the projected update are mixed profiles and satisfy
the support inequalities at every nonnegative tolerance. -/
theorem Game.projectedUpdate_fixed (g : Game) (valid : g.valid = true) (p : Nat → Nat → Rat)
    (fixed : ∀ i < g.actions.length, ∀ a < g.actionCount i, g.projectedUpdate p i a = p i a)
    {ε : Rat} (nonnegative : 0 ≤ ε) : g.MixedProfile p ∧ g.WellSupported ε p := by
  constructor
  · intro i hi
    have profile := g.projectedUpdate_mixed valid p i hi
    refine ⟨fun a ha => fixed i hi a ha ▸ profile.1 a ha, ?_⟩
    rw [← profile.2]
    exact congrArg List.sum (List.map_congr_left fun a ha => (fixed i hi a (List.mem_range.mp ha)).symm)
  · apply g.wellSupported_of_threshold_fixed p nonnegative
    intro i hi
    let τ := projectionThreshold (sortedScores (scoreList g p i))
    refine ⟨τ, fun a ha => ?_⟩
    have bound : a < (projectedScores g p i).length := (projectedScores_length g p i).symm ▸ ha
    have h := fixed i hi a ha
    change (projectedScores g p i)[a]?.getD 0 = p i a at h
    rw [List.getElem?_eq_getElem bound, Option.getD_some] at h
    simpa only [τ, projectedScores, simplexProjection, List.getElem_map, scoreList, List.getElem_range] using h

end TFNP.Polymatrix
