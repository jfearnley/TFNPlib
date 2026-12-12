import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.NormalizedPayoffs

/-! # Correctness of rational recovery for one dual pass -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix BimatrixRecovery
open TypeOneColumnSimulation (normalizeWeights)

private theorem rawColumnWeight_spec (ε : Rational) (epsDen : 0 < ε.denominator)
    (selected : List Pair) (actions : List ColumnAction) (weights : List Rational)
    (probabilities : ∀ q ∈ weights, Rational.probability q = true) (j : Nat) :
    let w := rawColumnWeight (ε.mulRaw ⟨3, 1⟩) selected actions weights j
    0 < w.denominator ∧ 0 ≤ w.toRat ∧ w.toRat =
      columnWeight selected ε.toRat (fun c => (probabilityAt weights (actions.idxOf c)).toRat) j := by
  dsimp only
  unfold rawColumnWeight columnWeight
  generalize probabilityColumn selected j = label
  have good (c : ColumnAction) := probabilityAt_unit weights probabilities (actions.idxOf c)
  cases label with
  | sum i => exact ⟨(good (.sum i)).1, (good (.sum i)).2.1, rfl⟩
  | trigger p side => exact ⟨(good (.trigger p side)).1, (good (.trigger p side)).2.1, rfl⟩
  | original j => exact ⟨(good (.original j)).1, (good (.original j)).2.1, rfl⟩
  | part p side =>
      let q := probabilityAt weights (actions.idxOf (.part p side))
      have den : 0 < q.denominator := (good (.part p side)).1
      have nonneg : 0 ≤ q.toRat := (good (.part p side)).2.1
      have compare := Rational.le_iff_of_pos (Rational.mulRaw_pos epsDen (by decide : 0 < (⟨3, 1⟩ : Rational).denominator)) den
      rw [Rational.mulRaw_toRat, show (⟨3, 1⟩ : Rational).toRat = 3 by rfl, mul_comm] at compare
      change 0 < (if (ε.mulRaw ⟨3, 1⟩).le q then q else Rational.zero).denominator ∧
        0 ≤ (if (ε.mulRaw ⟨3, 1⟩).le q then q else Rational.zero).toRat ∧
        (if (ε.mulRaw ⟨3, 1⟩).le q then q else Rational.zero).toRat = cutoff ε.toRat q.toRat
      by_cases keep : 3 * ε.toRat ≤ q.toRat
      · rw [ite_eq_left (compare.mpr keep), cutoff, ite_eq_left keep]
        exact ⟨den, nonneg, rfl⟩
      · have stop : ¬ (ε.mulRaw ⟨3, 1⟩).le q = true := fun h => keep (compare.mp h)
        rw [ite_eq_right stop, cutoff, ite_eq_right keep]
        exact ⟨by decide, le_refl 0, rfl⟩

/-- An accepted target answer is transformed into an accepted source
answer at any tolerance allowing the established quadratic loss. -/
theorem recover_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (source : SourcePayoffs rows.length columns.length a b)
    (shape : ∀ j < columns.length, BimatrixStageTwo.ColumnShape ((List.range rows.length).map fun i => a.entry i j))
    (rowPos : 0 < rows.length) (colPos : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true) (validB : b.valid columns.length rows.length = true)
    (ε δ : Rational) (epsDen : 0 < ε.denominator) (δDen : 0 < δ.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : 1200 * ((max rows.length columns.length : Nat) : Rat)^2 * ε.toRat < 1)
    (tolerance : 5800 * ((max rows.length columns.length : Nat) : Rat)^2 * ε.toRat ≤ δ.toRat)
    (p : Profile) (accepted : checkSupportedProfile ε (simulate rows columns a b) p = true) :
    checkSupportedProfile δ ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ (recover ε rows columns a p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let target := simulate rows columns a b
  let selected := pairs rows.length columns.length a
  let rs := rowsFor rows.length columns.length a
  let cs := columnsFor rows.length columns.length a
  let x := fun r => p.toRat 0 (rs.idxOf r)
  let y := fun c => p.toRat 1 (cs.idxOf c)
  let cutoffWeight := rawColumnWeight (ε.mulRaw ⟨3, 1⟩) selected cs (p.row 1)
  let rowWeights := (List.range rows.length).map fun i => p.prob 0 (rs.idxOf (.original i))
  let columnWeights := (List.range columns.length).map cutoffWeight
  let out := recover ε rows columns a p
  have valid : g.valid = true := by
    simp [g, Game.valid, Edge.valid, Game.actionCount, rowPos, colPos, validA, validB]
  have tvalid := simulate_valid rows columns a b rowPos colPos validA validB shape
  obtain ⟨mixed, supported⟩ := (checkSupportedProfile_iff ε target p tvalid epsDen).mp accepted
  have eq : SimulationEquilibrium rows.length columns.length a b ε.toRat x y :=
    simulate_equilibrium rows columns a b ε.toRat p.toRat (checkMixedProfile_sound _ _ mixed) supported
  have probs := checkMixedProfile_probabilities _ _ mixed
  have goodRows : ∀ q ∈ rowWeights, 0 < q.denominator ∧ 0 ≤ q.toRat := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    have bounds := probabilityAt_unit (p.row 0) (probs 0) (rs.idxOf (.original i))
    exact ⟨bounds.1, bounds.2.1⟩
  have columnSpec (j : Nat) := rawColumnWeight_spec ε epsDen selected cs (p.row 1) (probs 1) j
  have goodColumns : ∀ q ∈ columnWeights, 0 < q.denominator ∧ 0 ≤ q.toRat := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨(columnSpec j).1, (columnSpec j).2.1⟩
  have leftMass : (rowWeights.map Rational.toRat).sum = originalRowMass rows.length x := by
    simp only [rowWeights, List.map_map, Function.comp_def, originalRowMass, x, Profile.toRat]
  have rightMass : (columnWeights.map Rational.toRat).sum =
      retainedColumnMass selected (untouchedColumns selected columns.length) y ε.toRat := by
    simp only [columnWeights, List.map_map]
    rw [← columnWeight_sum shape]
    apply congrArg List.sum
    exact List.map_congr_left fun j _ => (columnSpec j).2.2
  have npos : 0 < max rows.length columns.length := rowPos.trans_le (le_max_left ..)
  have nRat : (0 : Rat) < ((max rows.length columns.length : Nat) : Rat) := by exact_mod_cast npos
  obtain ⟨leftLower, rightLower⟩ := recovery_mass_bounds source npos shape eq nonnegative small
  have positiveLeft : 0 < (rowWeights.map Rational.toRat).sum := by
    rw [leftMass]
    exact (one_div_pos.mpr (mul_pos (by norm_num) nRat)).trans_le leftLower
  have positiveRight : 0 < (columnWeights.map Rational.toRat).sum := by
    rw [rightMass]
    exact (one_div_pos.mpr (mul_pos (by norm_num) nRat)).trans_le rightLower
  have leftScale (i : Nat) (hi : i < rows.length) : originalRowMass rows.length x * out.toRat 0 i = x (.original i) := by
    change originalRowMass rows.length x * (probabilityAt (normalizeWeights rowWeights) i).toRat = _
    rw [← leftMass, normalizeWeights_at rowWeights (fun q hq => (goodRows q hq).1) positiveLeft
      (by simpa only [rowWeights, List.length_map, List.length_range] using hi)]
    simp only [rowWeights, probabilityAt, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
    rfl
  have rightScale (j : Nat) (hj : j < columns.length) :
      retainedColumnMass selected (untouchedColumns selected columns.length) y ε.toRat * out.toRat 1 j =
        columnWeight selected ε.toRat y j := by
    change retainedColumnMass selected (untouchedColumns selected columns.length) y ε.toRat *
      (probabilityAt (normalizeWeights columnWeights) j).toRat = _
    rw [← rightMass, normalizeWeights_at columnWeights (fun q hq => (goodColumns q hq).1) positiveRight
      (by simpa only [columnWeights, List.length_map, List.length_range] using hj)]
    simp only [columnWeights, probabilityAt, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
    exact (columnSpec j).2.2
  obtain ⟨lp, ls⟩ := normalizeWeights_spec rowWeights goodRows positiveLeft
  obtain ⟨rp, rSum⟩ := normalizeWeights_spec columnWeights goodColumns positiveRight
  have checked : checkMixedProfile g out = true := checked_profile rows columns a b _ _
    (by simp [normalizeWeights]) (by simp [normalizeWeights]) lp rp ls rSum
  have result := normalized_wellSupported source npos shape eq nonnegative small out.toRat leftScale rightScale
  apply (checkSupportedProfile_iff δ g out valid δDen).mpr
  exact ⟨checked, fun i hi j hj k hk played => (result i hi j hj k hk played).trans tolerance⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
