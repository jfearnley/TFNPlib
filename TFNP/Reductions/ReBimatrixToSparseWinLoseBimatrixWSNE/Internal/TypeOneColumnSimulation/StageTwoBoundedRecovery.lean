import TFNP.Problems.BimatrixWSNE.RoundedWitness
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageTwoRecovery

/-!
# Bounded witnesses for the two level-four passes

The raw recovery spends half the stage-one tolerance. Rounding on a
grid with a seventh-power size uses the remaining half and gives a
witness within the source verifier's encoding budget.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix Polymatrix.GridRounding

def stageTwoGrid (g : Game) : Nat := 6144 * 17088^2 * (g.actionCount 0)^7

def recoverStageTwoBounded (ε : Rational) (g : Game) (p : Profile) : Profile :=
  roundProfile (stageTwoGrid g) (recoverStageTwo ε g p)

private theorem stageOnePayoff_bound {a : PayoffMatrix} {n i j : Nat}
    (shape : BimatrixStageOne.MatrixShape n a) (hi : i < n) (hj : j < n) :
    |(a.entry i j).toRat| ≤ 8 := by
  rcases stageOne_entry_values shape hi hj with (zero | one | two) | four
  · norm_num [zero]
  · norm_num [one]
  · norm_num [two, Rational.toRat_eq_div]
  · norm_num [four, BimatrixStageOne.four, Rational.toRat_eq_div]

/-- Reverse the level-four passes and verify the rounded output at the
stage-one tolerance, including the encoded witness bound. -/
theorem recoverStageTwoBounded_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (size : rows.length = columns.length) (positive : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true)
    (validB : b.valid columns.length rows.length = true)
    (shapeA : BimatrixStageOne.CoveredMatrix columns.length a)
    (shapeB : BimatrixStageOne.CoveredMatrix columns.length b)
    (δ : Rational) (δDen : 0 < δ.denominator)
    (δLower : 1 / (192 * 17088^2 * (columns.length : Rat)^5) ≤ δ.toRat)
    (p : Profile)
    (accepted : let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
      let target := stageTwoGame g
      checkSupportedProfile (stageTwoTolerance (target.actionCount 0)) target p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let ε := stageTwoTolerance ((stageTwoGame g).actionCount 0)
    BimatrixWSNE.check ⟨g, δ⟩ (recoverStageTwoBounded ε g p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let ε := stageTwoTolerance ((stageTwoGame g).actionCount 0)
  let n := columns.length
  let half : Rational := ⟨1, 2 * (192 * 17088^2) * n^5⟩
  let grid := stageTwoGrid g
  have nPos : (0 : Rat) < n := by exact_mod_cast positive
  have gridEq : grid = 6144 * 17088^2 * n^7 := by
    change 6144 * 17088^2 * rows.length^7 = 6144 * 17088^2 * n^7
    rw [size]
  have gridPos : 0 < grid := by rw [gridEq]; positivity
  have halfDen : 0 < half.denominator := by
    change 0 < 2 * (192 * 17088^2) * n^5
    positivity
  have halfEq : half.toRat = 1 / (2 * (192 * 17088^2) * (n : Rat)^5) := by
    rw [Rational.toRat_eq_div]
    change (1 : Rat) / ((2 * (192 * 17088^2) * n^5 : Nat) : Rat) = _
    push_cast
    norm_num
  have rowPos : 0 < rows.length := size.symm ▸ positive
  have valid : g.valid = true := by
    simp [g, Game.valid, Edge.valid, Game.actionCount, rowPos, positive, validA, validB]
  have back := recoverStageTwo_checked size positive validA validB shapeA shapeB half halfDen
    (halfEq.symm ▸ le_rfl) p accepted
  have roundingError : half.toRat + 2 * (8 * (n : Rat)^2 / grid) ≤ δ.toRat := by
    rw [halfEq, gridEq]
    have h : 1 / (2 * (192 * 17088^2) * (n : Rat)^5) +
        2 * (8 * (n : Rat)^2 / ((6144 * 17088^2 * n^7 : Nat) : Rat)) =
        1 / (192 * 17088^2 * (n : Rat)^5) := by
      push_cast
      field_simp [ne_of_gt nPos]
      ring
    rw [h]
    exact δLower
  exact BimatrixWSNE.roundProfile_check size grid gridPos (by norm_num : (0 : Rat) ≤ 8)
    (fun _ hi _ hj => stageOnePayoff_bound shapeA.1 (size ▸ hi) hj)
    (fun _ hi _ hj => stageOnePayoff_bound shapeB.1 hi (size ▸ hj)) valid
    (BimatrixWSNE.grid_fits g (6144 * 17088^2) 7 (by decide) (by decide))
    half δ halfDen δDen roundingError (recoverStageTwo ε g p) back

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
