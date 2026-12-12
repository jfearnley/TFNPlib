import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.BimatrixRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.NormalizedPayoffs

/-!
# Correctness of the rational recovery procedure

An accepted target profile gives nonnegative weights with positive sums.
The recovery procedure computes two probability vectors by conditioning.
The normalized payoff estimates then imply acceptance by the source
well-supported-equilibrium checker at the recovered tolerance.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix BimatrixRecovery

/-- The executable output of one type-one simulation is a source
well-supported equilibrium. The certificate checks the recovered
profile at any tolerance at or above the displayed quadratic bound. -/
theorem recover_checked {level : Level} {rows columns : List Unit} {a b : PayoffMatrix}
    (source : SourcePayoffs level columns.length a b) (size : rows.length = columns.length)
    (npos : 0 < columns.length) (validA : a.valid rows.length columns.length = true)
    (validB : b.valid columns.length rows.length = true)
    (ε δ : Rational) (εDen : 0 < ε.denominator) (δDen : 0 < δ.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : ε.toRat ≤ 1 / (528 * (columns.length : Rat)^2))
    (tolerance : 17088 * (columns.length : Rat)^2 * ε.toRat ≤ δ.toRat)
    (p : Profile) (accepted : checkSupportedProfile ε (simulate level rows columns a b) p = true) :
    checkSupportedProfile δ ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ (recover level ε rows columns a p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let gs := simulate level rows columns a b
  let parts := (List.range columns.length).partition (selectedColumn level a)
  let x := fun r => p.toRat 0 ((rowActions parts.1 rows).idxOf r)
  let y := fun c => p.toRat 1 ((columnActions parts.1 parts.2).idxOf c)
  let cutoff := ε.mulRaw ⟨11, 1⟩
  let rowWeights := (List.range rows.length).map fun i => p.prob 0 (2 * parts.1.length + i)
  let columnWeights := (List.range columns.length).map (retainedColumnWeight cutoff parts.1 parts.2 (p.row 1))
  let out := recover level ε rows columns a p
  have rowPos : 0 < rows.length := size.symm ▸ npos
  have valid : g.valid = true := by
    simp [g, Game.valid, Edge.valid, Game.actionCount, rowPos, npos, validA, validB]
  have targetValid := simulate_valid level rows columns a b rowPos npos validA validB
  obtain ⟨mixed, supported⟩ := (checkSupportedProfile_iff ε gs p targetValid εDen).mp accepted
  have eq := simulate_equilibrium level rows columns a b ε.toRat p.toRat
    (checkMixedProfile_sound _ _ mixed) supported
  have probs := checkMixedProfile_probabilities _ _ mixed
  have goodAt (i j : Nat) : 0 < (p.prob i j).denominator ∧ 0 ≤ p.toRat i j :=
    let h := probabilityAt_unit (p.row i) (probs i) j
    ⟨h.1, h.2.1⟩
  have goodRows : ∀ q ∈ rowWeights, 0 < q.denominator ∧ 0 ≤ q.toRat := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact goodAt 0 _
  have goodColumns : ∀ q ∈ columnWeights, 0 < q.denominator ∧ 0 ≤ q.toRat := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    unfold retainedColumnWeight
    dsimp only
    split
    · split
      · exact goodAt 1 _
      · exact ⟨by decide, by norm_num⟩
    · exact goodAt 1 _
  obtain ⟨cutoffDen, cutoffEq⟩ := recoveryCutoff_spec ε εDen
  have certDen (q : Rational) (hq : q ∈ p.row 1) : 0 < q.denominator :=
    ((Rational.valid_iff q).mp ((Rational.probability_iff q).mp (probs 1 q hq)).1).1
  have hs : parts.1.Nodup := by simp only [parts, List.partition_eq_filter_filter]; exact List.nodup_range.filter _
  have leftMass : (rowWeights.map Rational.toRat).sum = originalRowMass rows x := by
    simp only [rowWeights, List.map_map, Function.comp_def]
    exact originalRowWeights_sum parts.1 rows hs p
  have rightMass : (columnWeights.map Rational.toRat).sum = retainedColumnMass parts.1 parts.2 ε.toRat y := by
    simp only [columnWeights, List.map_map, Function.comp_def]
    exact retainedColumnWeights_sum level _ a _ certDen cutoff cutoffDen cutoffEq
  obtain ⟨lowerLeft, lowerRight⟩ := recovery_mass_bounds source npos rows size eq nonnegative small
  have nRat : (0 : Rat) < columns.length := by exact_mod_cast npos
  have positiveLeft : 0 < (rowWeights.map Rational.toRat).sum := by
    rw [leftMass]
    exact (div_pos (by norm_num) (by positivity)).trans_le lowerLeft
  have positiveRight : 0 < (columnWeights.map Rational.toRat).sum := by
    rw [rightMass]
    exact (div_pos (by norm_num) (by positivity)).trans_le lowerRight
  have leftScale (i : Nat) (hi : i < rows.length) : originalRowMass rows x * out.toRat 0 i = x (.original i) := by
    change originalRowMass rows x * (probabilityAt (normalizeWeights rowWeights) i).toRat = _
    rw [← leftMass, normalizeWeights_at rowWeights (fun q hq => (goodRows q hq).1) positiveLeft
      (by simpa only [rowWeights, List.length_map, List.length_range] using hi)]
    have value : probabilityAt rowWeights i = p.prob 0 (2 * parts.1.length + i) := by
      simp only [rowWeights, probabilityAt, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some]
    rw [value]
    exact originalRowWeight_toRat parts.1 rows hs p hi
  have rightScale (j : Nat) (hj : j < columns.length) :
      retainedColumnMass parts.1 parts.2 ε.toRat y * out.toRat 1 j = columnWeight parts.1 ε.toRat y j := by
    change retainedColumnMass parts.1 parts.2 ε.toRat y * (probabilityAt (normalizeWeights columnWeights) j).toRat = _
    rw [← rightMass, normalizeWeights_at columnWeights (fun q hq => (goodColumns q hq).1) positiveRight
      (by simpa only [columnWeights, List.length_map, List.length_range] using hj)]
    have value : probabilityAt columnWeights j = retainedColumnWeight cutoff parts.1 parts.2 (p.row 1) j := by
      simp only [columnWeights, probabilityAt, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some]
    rw [value]
    exact retainedColumnWeight_toRat level _ a _ certDen cutoff cutoffDen cutoffEq hj
  obtain ⟨lp, ls⟩ := normalizeWeights_spec rowWeights goodRows positiveLeft
  obtain ⟨rp, rs⟩ := normalizeWeights_spec columnWeights goodColumns positiveRight
  have checked : checkMixedProfile g out = true :=
    checked_profile rows columns a b _ _
      (by simp [normalizeWeights]) (by simp [normalizeWeights]) lp rp ls rs
  have result := normalized_wellSupported source npos size eq nonnegative small out.toRat leftScale rightScale
  apply (checkSupportedProfile_iff δ g out valid δDen).mpr
  exact ⟨checked, fun i hi j hj k hk played => (result i hi j hj k hk played).trans tolerance⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
