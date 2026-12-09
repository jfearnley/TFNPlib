import TFNP.Data.Polymatrix.TwoAction
import TFNP.Core.Encodings

/-!
# Graph restrictions for two-action games

The graph is given by a list of interactions. Degree counts the interactions
incident to a player, including multiplicity. A supplied coloring states
the bipartition and is checked on every interaction.
-/

namespace TFNP.Polymatrix

def colorAt (colors : Bits) (i : Nat) : Bool := colors[i]?.getD false

def Edge₂.validColors (e : Edge₂) (players : Nat) (colors : Bits) : Bool :=
  e.left < players && e.right < players && colorAt colors e.left != colorAt colors e.right

def TwoActionGame.validGraph (g : TwoActionGame) (colors : Bits) : Bool :=
  colors.length == g.players.length &&
    g.edges.all (fun e => e.validColors g.players.length colors) &&
    (List.range g.players.length).all (fun i => g.degree i ≤ 3)

theorem TwoActionGame.endpoints_of_validGraph {g : TwoActionGame} {colors : Bits}
    (checked : g.validGraph colors = true) :
    g.EndpointsInBounds ∧ ∀ e ∈ g.edges, e.left ≠ e.right := by
  simp only [TwoActionGame.validGraph, Bool.and_eq_true, List.all_eq_true] at checked
  have colored (e : Edge₂) (he : e ∈ g.edges) :
      (e.left < g.players.length ∧ e.right < g.players.length) ∧
        colorAt colors e.left ≠ colorAt colors e.right := by
    simpa only [Edge₂.validColors, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] using
      checked.1.2 e he
  exact ⟨fun e he => (colored e he).1,
    fun e he eq => (colored e he).2 (congrArg (colorAt colors) eq)⟩

def checkGraph (data : TwoActionGame × Bits) : Bool := data.1.validGraph data.2

ptime_compile checkGraph

end TFNP.Polymatrix
