import TFNP.Data.Polymatrix.Probability
import TFNP.Data.Polymatrix.TwoAction.Payoffs

/-!
# Rational profiles in two-action polymatrix games

Read the interactions contributing to each player’s expected payoff difference.
-/

namespace TFNP.Polymatrix

def Edge₂.interaction (edge : Edge₂) (profile : List TFNP.Rational) (i : Nat) :
    Option Interaction :=
  if i == edge.left then some (edge.leftPayoff, probabilityAt profile edge.right)
  else if i == edge.right then some (edge.rightPayoff, probabilityAt profile edge.left)
  else none

def TwoActionGame.interactions (g : TwoActionGame) (profile : List TFNP.Rational) (i : Nat) :
    List Interaction :=
  g.edges.filterMap (fun edge => edge.interaction profile i)

theorem TwoActionGame.gain_interactions (g : TwoActionGame) (profile : List TFNP.Rational) (i : Nat) :
    ((g.interactions profile i).map (fun (m, p) => m.gain p.toRat)).sum =
      g.gain (fun j => (probabilityAt profile j).toRat) i := by
  unfold TwoActionGame.interactions TwoActionGame.gain
  generalize g.edges = edges
  induction edges with
  | nil => rfl
  | cons e tail ih =>
    let p := fun j => (probabilityAt profile j).toRat
    have eq : (e.interaction profile i).elim 0 (fun item => item.1.gain item.2.toRat) = e.gain p i := by
      simp only [Edge₂.interaction, Edge₂.gain, p]
      split <;> try rfl
      split <;> rfl
    cases selected : e.interaction profile i with
    | none =>
      have value : e.gain p i = 0 := eq.symm.trans (by rw [selected]; rfl)
      simp only [List.filterMap_cons, selected, List.map_cons, List.sum_cons, ih]
      change _ = e.gain p i + _
      rw [value, zero_add]
    | some item =>
      have value : e.gain p i = item.1.gain item.2.toRat := eq.symm.trans (by rw [selected]; rfl)
      simp only [List.filterMap_cons, selected, List.map_cons, List.sum_cons, ih]
      change _ = e.gain p i + _
      rw [value]

theorem TwoActionGame.interactions_length (g : TwoActionGame) (profile : List Rational) (i : Nat) :
    (g.interactions profile i).length = g.degree i := by
  rw [TwoActionGame.interactions, TwoActionGame.degree, List.length_filterMap_eq_countP]
  apply List.countP_congr
  intro e _
  rw [Edge₂.interaction, Edge₂.incident]
  cases i == e.left <;> cases i == e.right <;> rfl

end TFNP.Polymatrix
