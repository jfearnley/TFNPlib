import TFNP.Reductions.TypeOneColumnSimulation.RecoveryCorrectness

/-!
# Recovery for either choice of simulated player

Payoff matrices use owner-first indexing. Exchanging the players
exchanges the matrices and the mixed-profile rows. This carries every
well-supported-equilibrium witness through the exchange, so one recovery
proof applies to both orientations.
-/

namespace TFNP.TypeOneColumnSimulation

open Polymatrix

private theorem swap_valid {rows columns : List Unit} {a b : PayoffMatrix}
    (valid : (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).valid = true) :
    (⟨[columns, rows], [⟨0, 1, b, a⟩]⟩ : Game).valid = true := by
  simpa [Game.valid, Edge.valid, Game.actionCount, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm] using valid

private theorem swap_checked {rows columns : List Unit} {a b : PayoffMatrix}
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

end TFNP.TypeOneColumnSimulation
