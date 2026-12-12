import TFNP.Problems.PolymatrixWSNE.Verifier
import TFNP.Data.Polymatrix.Nash

/-!
# Exact Nash equilibrium in a path polymatrix game

Player indices give the order along the path. For consecutive players, the
edge record contains both rational payoff matrices, each from its owner's
perspective. An answer is a rational mixed profile that assigns positive
probability only to best responses.

## Reference

Deligkas, Fearnley and Savani, Theorem 17 of
[Path Polymatrix Games are PPAD-hard](https://arxiv.org/abs/2002.12119v2).
-/

namespace TFNP.PathPolymatrixNash

open Polymatrix

/-- The game has at least one player and its edges are exactly the consecutive
pairs in path order. Each player has at most `maxActions` actions. -/
def WellFormed (maxActions : Nat) (g : Game) : Prop :=
  g.valid = true ∧
  0 < g.actions.length ∧
  (∀ actions ∈ g.actions, actions.length ≤ maxActions) ∧
  g.edges.map (fun e => (e.left, e.right)) =
    (List.range (g.actions.length - 1)).map (fun i => (i, i + 1))

abbrev Instance (maxActions : Nat) := {g : Game // WellFormed maxActions g}

def problem (maxActions : Nat) : Problem :=
  PolymatrixWSNE.problemFor (WellFormed maxActions) Rational.zero

/-- Every accepted profile has total mass one for each player and every
action in its support maximizes its expected payoff. -/
theorem isSolution_iff (maxActions : Nat) (g : Instance maxActions) (p : Profile) :
    (problem maxActions).IsSolution g p ↔
      PolymatrixWSNE.checkBudget g.val p = true ∧
        checkMixedProfile g.val p = true ∧ g.val.WellSupported 0 p.toRat := by
  change PolymatrixWSNE.check Rational.zero g.val p = true ↔ _
  have den : 0 < Rational.zero.normalize.denominator :=
    ((Rational.valid_iff _).mp (Rational.normalize_valid _)).1
  have tolerance : Rational.zero.normalize.toRat = 0 := by
    rw [Rational.normalize_toRat, Rational.toRat_eq_div]
    change (0 : Rat) / 1 = 0
    exact zero_div _
  rw [PolymatrixWSNE.check, PolymatrixWSNE.checkCanonical, Bool.and_eq_true,
    checkSupportedProfile_iff _ _ _ g.property.1 den, tolerance]

/-- An accepted profile has no profitable unilateral pure deviation. -/
theorem isNash_of_isSolution (maxActions : Nat) (g : Instance maxActions) (p : Profile)
    (accepted : (problem maxActions).IsSolution g p) : g.val.ApproximateNash 0 p.toRat := by
  obtain ⟨_, mixed, supported⟩ := (isSolution_iff maxActions g p).mp accepted
  exact g.val.approximateNash_of_exactWellSupported p.toRat (le_refl 0)
    (checkMixedProfile_sound g.val p mixed) supported

end TFNP.PathPolymatrixNash

namespace TFNP

def pathPolymatrixNash (maxActions : Nat) : FNPProblem :=
  ⟨PathPolymatrixNash.problem maxActions,
    ⟨PolymatrixWSNE.verifierFor (PathPolymatrixNash.WellFormed maxActions) Rational.zero⟩⟩

end TFNP
