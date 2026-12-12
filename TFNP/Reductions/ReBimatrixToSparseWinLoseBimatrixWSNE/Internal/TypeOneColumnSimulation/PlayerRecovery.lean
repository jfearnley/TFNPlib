import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.RecoveryCorrectness

/-!
# Recovery for either choice of simulated player

Payoff matrices use owner-first indexing. Exchanging the players
exchanges the matrices and the mixed-profile rows. This carries every
well-supported-equilibrium witness through the exchange, so one recovery
proof applies to both orientations.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix BimatrixRecovery

set_option maxHeartbeats 1500000 in
/-- Either orientation of the executable simulation recovers an accepted
source equilibrium at the same quadratic tolerance loss. -/
theorem recoverPlayer_checked {level : Level} {rows columns : List Unit} {a b : PayoffMatrix}
    (columnPlayer : Bool)
    (source : match columnPlayer with
      | false => SourcePayoffs level columns.length a b
      | true => SourcePayoffs level rows.length b a)
    (size : rows.length = columns.length) (npos : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true)
    (validB : b.valid columns.length rows.length = true)
    (ε δ : Rational) (εDen : 0 < ε.denominator) (δDen : 0 < δ.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : ε.toRat ≤ 1 / (528 * (columns.length : Rat)^2))
    (tolerance : 17088 * (columns.length : Rat)^2 * ε.toRat ≤ δ.toRat)
    (p : Profile)
    (accepted : checkSupportedProfile ε
      (simulatePlayer level columnPlayer ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩) p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    checkSupportedProfile δ g (recoverPlayer level ε columnPlayer g p) = true := by
  cases columnPlayer
  · exact recover_checked source size npos validA validB ε δ εDen δDen nonnegative small tolerance p accepted
  · have rowPos : 0 < rows.length := size.symm ▸ npos
    have transposedValid : (⟨[columns, rows], [⟨0, 1, b, a⟩]⟩ : Game).valid = true := by
      simp [Game.valid, Edge.valid, Game.actionCount, rowPos, npos, validA, validB]
    let parts := (List.range rows.length).partition (selectedColumn level b)
    let rs := rowActions parts.1 columns
    let cs := columnActions parts.1 parts.2
    have simValid :
        (⟨[rs.map fun _ => (), cs.map fun _ => ()],
          [⟨0, 1, rs.map fun i => cs.map (leftPayoff level b i),
            cs.map fun j => rs.map (rightPayoff a j)⟩]⟩ : Game).valid = true :=
      simulate_valid level columns rows b a npos rowPos validB validA
    have reversed := swap_checked (swap_valid simValid) ε εDen p accepted
    have recovered := recover_checked source size.symm rowPos validB validA ε δ εDen δDen nonnegative
      (size.symm ▸ small) (size.symm ▸ tolerance) [p.row 1, p.row 0] reversed
    let out := recover level ε columns rows b [p.row 1, p.row 0]
    change checkSupportedProfile δ ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ [out.row 1, out.row 0] = true
    exact swap_checked transposedValid δ δDen out recovered

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
