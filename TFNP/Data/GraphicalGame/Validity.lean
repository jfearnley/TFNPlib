import TFNP.Data.GraphicalGame.Basic
import Mathlib.Data.List.Dedup

/-! # Validity of the players and tables of a graphical game -/

namespace TFNP.GraphicalGame

theorem Game.valid_player_iff (g : Game) : g.valid = true ↔
    ∀ i (hi : i < g.players.length), g.players[i].valid g.players.length i = true := by
  rw [Game.valid, List.all_eq_true]
  constructor
  · intro valid i hi
    apply valid (g.players[i], i)
    exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
  · intro valid entry member
    rcases entry with ⟨player, i⟩
    have found := List.mem_zipIdx_iff_getElem?.mp member
    obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp found
    change g.players[i] = player at eq
    change player.valid g.players.length i = true
    rw [← eq]
    exact valid i hi

theorem Player.valid_iff (player : Player) (n i : Nat) : player.valid n i = true ↔
    (∀ j ∈ player.neighbors, j < n ∧ j ≠ i) ∧ player.neighbors.Nodup ∧
      player.table.valid player.neighbors.length = true := by
  simp only [Player.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq, ← List.nodup_iff_length_dedup_eq, and_assoc]

end TFNP.GraphicalGame
