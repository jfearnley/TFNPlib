import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.PlayerRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoConstruction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.TwoPassTolerance

/-!
# Equilibrium recovery through the level-four passes

The active player in the second pass still has a stage-one matrix;
the other player now has a covered stage-two matrix. The two quadratic
losses fit half the source tolerance at an inverse-ninth-power target
tolerance.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

def stageTwoTolerance (actions : Nat) : Rational :=
  twoPassTolerance (192 * 17088^2) 5 actions

def stageTwoAccuracy (actions : Nat) : Rat := (stageTwoTolerance actions).toRat

def recoverStageTwo (ε : Rational) (g : Game) (p : Profile) : Profile :=
  let middle := simulatePlayer .four false g
  let η := intermediateTolerance ε (middle.actionCount 0)
  recoverPlayer .four η false g (recoverPlayer .four ε true middle p)

private theorem SourcePayoffs.ofStageOneAndStageTwo {a b : PayoffMatrix} {n : Nat}
    (valid : a.valid n n = true) (active : BimatrixStageOne.CoveredMatrix n a)
    (passive : BimatrixStageTwo.CoveredMatrix n b) : SourcePayoffs .four n a b := by
  have both := SourcePayoffs.ofStageOne valid active active
  refine ⟨both.leftLength, both.activeValues, ?_, active.2, passive.2.2.2⟩
  intro i hi j hj
  have allowed := (passive.2.1 j hj).1 (b.entry i j) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  rcases allowed with zero | one | two
  · norm_num [zero]
  · norm_num [one]
  · norm_num [two, Rational.toRat_eq_div]

set_option maxHeartbeats 2000000 in
/-- Recover through both level-four passes. The output satisfies the
well-supported-equilibrium checker at half the stage-one tolerance,
leaving the other half for bounded-grid rounding. -/
theorem recoverStageTwo_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (size : rows.length = columns.length) (positive : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true)
    (validB : b.valid columns.length rows.length = true)
    (shapeA : BimatrixStageOne.CoveredMatrix columns.length a)
    (shapeB : BimatrixStageOne.CoveredMatrix columns.length b)
    (δ : Rational) (δDen : 0 < δ.denominator)
    (δLower : 1 / (2 * (192 * 17088^2) * (columns.length : Rat)^5) ≤ δ.toRat)
    (p : Profile)
    (accepted : let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
      let target := stageTwoGame g
      checkSupportedProfile (stageTwoTolerance (target.actionCount 0)) target p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let ε := stageTwoTolerance ((stageTwoGame g).actionCount 0)
    checkSupportedProfile δ g (recoverStageTwo ε g p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let parts := (List.range columns.length).partition (selectedColumn .four a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  let rows₁ := rs.map (fun _ => ())
  let cols₁ := cs.map (fun _ => ())
  let a₁ : PayoffMatrix := rs.map fun i => cs.map (leftPayoff .four a i)
  let b₁ : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
  let middle : Game := ⟨[rows₁, cols₁], [⟨0, 1, a₁, b₁⟩]⟩
  let n := columns.length
  let m := rows₁.length
  let k := (stageTwoGame g).actionCount 0
  let ε := stageTwoTolerance k
  let η := intermediateTolerance ε m
  have sizes := simulate_actionCount .four rows columns a b
  have square : rows₁.length = cols₁.length := by
    simpa only [rows₁, cols₁, List.length_map] using square_actions .four rows columns a size
  have grow₁ : n ≤ m := by
    change columns.length ≤ (simulate .four rows columns a b).actionCount 0
    rw [sizes.1, size]
    omega
  have grow₂ : m ≤ k := by
    change rows₁.length ≤ (simulate .four cols₁ rows₁ b₁ a₁).actionCount 1
    rw [(simulate_actionCount .four cols₁ rows₁ b₁ a₁).2]
    omega
  have positive₁ : 0 < cols₁.length := square ▸ (positive.trans_le grow₁)
  have coefPos : (0 : Nat) < 192 * 17088^2 := by decide
  have validε : ε.valid = true := twoPassTolerance_valid coefPos (positive.trans_le (grow₁.trans grow₂))
  have εDen := ((Rational.valid_iff _).mp validε).1
  have ηDen : 0 < η.denominator := Rational.mulRaw_pos εDen (show (0 : Nat) < 1 by decide)
  have ηValue : η.toRat = 17088 * (m : Rat)^2 * ε.toRat := intermediateTolerance_value ε m
  obtain ⟨εNonnegative, ηNonnegative, εSmall, ηSmall, error⟩ := twoPassTolerance_bounds 5 coefPos positive grow₁ grow₂
  have validA₁ : a₁.valid rows₁.length cols₁.length = true := by
    simpa only [rows₁, cols₁, List.length_map] using
      table_valid rs cs _ (leftPayoff_valid .four a _ _ validA)
  have validB₁ : b₁.valid cols₁.length rows₁.length = true := by
    simpa only [rows₁, cols₁, List.length_map] using
      table_valid cs rs _ (rightPayoff_valid b _ _ validB)
  have shapeA₁ : BimatrixStageTwo.CoveredMatrix rows₁.length a₁ := by
    simpa only [rows₁, List.length_map] using active_stageTwo rows columns a size validA shapeA
  have shapeB₁ : BimatrixStageOne.CoveredMatrix rows₁.length b₁ := by
    rw [square]
    simpa only [cols₁, List.length_map] using passive_stageOne .four rows columns a b size validB shapeB
  have condition₁ := SourcePayoffs.ofStageOne (size ▸ validA) shapeA shapeB
  have condition₂ := SourcePayoffs.ofStageOneAndStageTwo (square.symm ▸ validB₁) shapeB₁ shapeA₁
  have back₂ : checkSupportedProfile η middle (recoverPlayer .four ε true middle p) = true := by
    apply recoverPlayer_checked true condition₂ square positive₁ validA₁ validB₁ ε η εDen ηDen εNonnegative
    · exact square ▸ εSmall
    · rw [ηValue, ← square]
    · exact accepted
  have bound : 17088 * (n : Rat)^2 * η.toRat ≤ δ.toRat := by
    rw [ηValue]
    apply le_trans error
    push_cast
    norm_num at δLower ⊢
    exact δLower
  exact recoverPlayer_checked false condition₁ size positive validA validB η δ ηDen δDen
    (ηValue.symm ▸ ηNonnegative) (ηValue.symm ▸ ηSmall) bound _ back₂

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
