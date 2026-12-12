import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Recovery

/-! # Normalized rational strategies for bimatrix recovery maps -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixRecovery

open Polymatrix
open TypeOneColumnSimulation (normalizeWeights normalizeWeights_toRat rescaleProbability rescaleProbability_toRat)

theorem normalizeWeights_spec (weights : List Rational)
    (good : ∀ q ∈ weights, 0 < q.denominator ∧ 0 ≤ q.toRat)
    (positive : 0 < (weights.map Rational.toRat).sum) :
    (∀ q ∈ normalizeWeights weights, Rational.probability q = true) ∧
      ((normalizeWeights weights).map Rational.toRat).sum = 1 := by
  let total := (weights.map Rational.toRat).sum
  have den (q : Rational) (hq : q ∈ weights) := (good q hq).1
  obtain ⟨massDen, massEq⟩ := sumRaw_spec weights den
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    apply (Rational.probability_iff _).mpr
    refine ⟨Rational.normalize_valid _, ?_⟩
    rw [rescaleProbability_toRat _ _ massDen (den q hq) (massEq.symm ▸ positive), massEq]
    have bound : q.toRat ≤ total := by
      apply List.single_le_sum _ _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      exact (good u hu).2
    exact ⟨div_nonneg (good q hq).2 positive.le, (div_le_iff₀ positive).mpr (by simpa only [one_mul] using bound)⟩
  · rw [normalizeWeights_toRat weights den positive]
    change (weights.map (fun q => q.toRat / total)).sum = 1
    have mapEq : weights.map (fun q => q.toRat / total) =
        (weights.map Rational.toRat).map (fun q => q * total⁻¹) := by
      simp only [List.map_map, Function.comp_def, div_eq_mul_inv]
    rw [mapEq, List.sum_map_mul_right]
    change ((weights.map Rational.toRat).map id).sum * total⁻¹ = 1
    rw [List.map_id]
    exact mul_inv_cancel₀ positive.ne'

theorem normalizeWeights_at (weights : List Rational)
    (den : ∀ q ∈ weights, 0 < q.denominator)
    (positive : 0 < (weights.map Rational.toRat).sum) {i : Nat} (hi : i < weights.length) :
    (weights.map Rational.toRat).sum * (probabilityAt (normalizeWeights weights) i).toRat =
      (probabilityAt weights i).toRat := by
  obtain ⟨massDen, massEq⟩ := sumRaw_spec weights den
  have hq := List.getElem_mem (l := weights) hi
  simp only [probabilityAt, normalizeWeights, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]
  rw [rescaleProbability_toRat _ _ massDen (den _ hq) (massEq.symm ▸ positive), massEq]
  field_simp

private theorem indexed_values (row : List Rational) :
    ((List.range row.length).map (fun i => (probabilityAt row i).toRat)) = row.map Rational.toRat := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro j _ hj
    have inside : j < row.length := by simpa only [List.length_map] using hj
    simp only [List.getElem_map, List.getElem_range, probabilityAt, List.getElem?_eq_getElem inside, Option.getD_some]

theorem checked_profile (rows columns : List Unit) (a b : PayoffMatrix)
    (left right : List Rational) (leftLen : left.length = rows.length) (rightLen : right.length = columns.length)
    (leftGood : ∀ q ∈ left, Rational.probability q = true)
    (rightGood : ∀ q ∈ right, Rational.probability q = true)
    (leftSum : (left.map Rational.toRat).sum = 1)
    (rightSum : (right.map Rational.toRat).sum = 1) :
    checkMixedProfile ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ [left, right] = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let p : Profile := [left, right]
  have playerCases {i : Nat} (h : i < g.actions.length) : i = 0 ∨ i = 1 := by
    change i < 2 at h
    omega
  apply checkMixedProfile_complete g p rfl
  · intro i hi
    rcases playerCases hi with rfl | rfl
    · exact leftLen
    · exact rightLen
  · intro i hi
    rcases playerCases hi with rfl | rfl
    · exact leftGood
    · exact rightGood
  · intro i hi
    rcases playerCases hi with rfl | rfl
    · change (∀ j < rows.length, 0 ≤ (probabilityAt left j).toRat) ∧
        ((List.range rows.length).map (fun j => (probabilityAt left j).toRat)).sum = 1
      rw [← leftLen, indexed_values]
      exact ⟨fun j _ => (probabilityAt_unit _ leftGood j).2.1, leftSum⟩
    · change (∀ j < columns.length, 0 ≤ (probabilityAt right j).toRat) ∧
        ((List.range columns.length).map (fun j => (probabilityAt right j).toRat)).sum = 1
      rw [← rightLen, indexed_values]
      exact ⟨fun j _ => (probabilityAt_unit _ rightGood j).2.1, rightSum⟩

theorem swap_valid {rows columns : List Unit} {a b : PayoffMatrix}
    (valid : (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).valid = true) :
    (⟨[columns, rows], [⟨0, 1, b, a⟩]⟩ : Game).valid = true := by
  simpa [Game.valid, Edge.valid, Game.actionCount, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm] using valid

theorem swap_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (valid : (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).valid = true)
    (ε : Rational) (den : 0 < ε.denominator) (p : Profile)
    (accepted : checkSupportedProfile ε ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ p = true) :
    checkSupportedProfile ε ⟨[columns, rows], [⟨0, 1, b, a⟩]⟩ [p.row 1, p.row 0] = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let swapped : Game := ⟨[columns, rows], [⟨0, 1, b, a⟩]⟩
  let q : Profile := [p.row 1, p.row 0]
  obtain ⟨mixed, support⟩ := (checkSupportedProfile_iff ε g p valid den).mp accepted
  obtain ⟨width, lengths⟩ := checkMixedProfile_dimensions g p mixed
  have probs := checkMixedProfile_probabilities g p mixed
  have distr := checkMixedProfile_sound g p mixed
  change p.length = 2 at width
  have hi0 : 0 < g.actions.length := by change 0 < 2; decide
  have hi1 : 1 < g.actions.length := by change 1 < 2; decide
  have playerCases {i : Nat} (hi : i < swapped.actions.length) : i = 0 ∨ i = 1 := by
    change i < 2 at hi
    omega
  apply (checkSupportedProfile_iff ε swapped q (swap_valid valid) den).mpr
  constructor
  · apply checkMixedProfile_complete swapped q rfl
    · intro i hi
      rcases playerCases hi with rfl | rfl
      · have inside : 1 < p.length := by omega
        change (p.row 1).length = g.actionCount 1
        simpa only [Profile.row, List.getElem?_eq_getElem inside, Option.getD_some] using lengths 1 inside
      · have inside : 0 < p.length := by omega
        change (p.row 0).length = g.actionCount 0
        simpa only [Profile.row, List.getElem?_eq_getElem inside, Option.getD_some] using lengths 0 inside
    · intro i hi
      rcases playerCases hi with rfl | rfl
      · exact probs 1
      · exact probs 0
    · intro i hi
      rcases playerCases hi with rfl | rfl
      · exact distr 1 hi1
      · exact distr 0 hi0
  · intro i hi j hj k hk inSupport
    rcases playerCases hi with rfl | rfl
    · have bound := support 1 hi1 j hj k hk inSupport
      have agree : q.toRat 1 = p.toRat 0 := rfl
      simpa [g, swapped, Game.actionPayoff, Edge.actionPayoff, Game.actionCount, agree] using bound
    · have bound := support 0 hi0 j hj k hk inSupport
      have agree : q.toRat 0 = p.toRat 1 := rfl
      simpa [g, swapped, Game.actionPayoff, Edge.actionPayoff, Game.actionCount, agree] using bound

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixRecovery
