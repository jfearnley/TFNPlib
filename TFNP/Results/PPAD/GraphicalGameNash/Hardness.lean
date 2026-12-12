import TFNP.Problems.GraphicalGame.Verifier
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame
import TFNP.Results.PPAD.RestrictedPureCircuit.Hardness

/-! # Approximate Nash equilibrium is PPAD-hard below tolerance one half -/

namespace TFNP

open GraphicalGame RestrictedPureCircuitToGraphicalGame

private theorem nashHardFor (ε : Rational) (den : 0 < ε.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : ε.toRat < 1 / 2) (admissible : Game → Prop)
    (allows : ∀ g, g.valid = true → g.winLose = true → admissible g) :
    PPADHard (problemFor .nash ε admissible) := by
  let δ : Rat := (1 / 2 - ε.toRat) / 3
  have δpos : 0 < δ := by dsimp [δ]; linarith
  have δsmall : δ ≤ 1 / 6 := by dsimp [δ]; linarith
  have formula : ε.toRat = 1 / 2 - 3 * δ := by dsimp [δ]; ring
  obtain ⟨width, pos, enough⟩ := exists_width δ δpos
  exact restrictedPureCircuit_ppadHard.elim fun previous =>
    ⟨(toNash ε den width pos δ δpos δsmall formula enough allows).comp previous⟩

theorem graphicalGameNash_ppadHard (ε : Rational) (den : 0 < ε.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : ε.toRat < 1 / 2) : PPADHard (graphicalGameNash ε) :=
  nashHardFor ε den nonnegative small WellFormed (fun _ h _ => h)

theorem winLoseGraphicalGameNash_ppadHard (ε : Rational) (den : 0 < ε.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : ε.toRat < 1 / 2) : PPADHard (winLoseGraphicalGameNash ε) :=
  nashHardFor ε den nonnegative small WinLose (fun _ a b => ⟨a, b⟩)

end TFNP
