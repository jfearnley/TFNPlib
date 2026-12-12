import TFNP.Problems.GraphicalGame.Verifier
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame
import TFNP.Results.PPAD.RestrictedPureCircuit.Hardness

/-! # Well-supported equilibrium is PPAD-hard below tolerance one -/

namespace TFNP

open GraphicalGame RestrictedPureCircuitToGraphicalGame

private theorem supportedHardFor (ε : Rational) (den : 0 < ε.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : ε.toRat < 1) (admissible : Game → Prop)
    (allows : ∀ g, g.valid = true → g.winLose = true → admissible g) :
    PPADHard (problemFor .wellSupported ε admissible) := by
  obtain ⟨copies, pos, enough⟩ := exists_copies ε.toRat nonnegative small
  exact restrictedPureCircuit_ppadHard.elim fun previous =>
    ⟨(toWellSupported ε den copies pos enough allows).comp previous⟩

theorem graphicalGameWSNE_ppadHard (ε : Rational) (den : 0 < ε.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : ε.toRat < 1) : PPADHard (graphicalGameWSNE ε) :=
  supportedHardFor ε den nonnegative small WellFormed (fun _ h _ => h)

theorem winLoseGraphicalGameWSNE_ppadHard (ε : Rational) (den : 0 < ε.denominator)
    (nonnegative : 0 ≤ ε.toRat) (small : ε.toRat < 1) : PPADHard (winLoseGraphicalGameWSNE ε) :=
  supportedHardFor ε den nonnegative small WinLose (fun _ a b => ⟨a, b⟩)

end TFNP
