import TFNP.Reductions.EndOfLineToStrongSperner.SnakeEmbedding

/-! # Decoding sign-covering samples through one grid fold -/

namespace TFNP.PlanarPath

private theorem mixed_of_square {s x y : Nat} {a b : GridPoint}
    (ha : inSnakeSquare x y a) (hb : inSnakeSquare x y b)
    (positive : snakeDirection s a = true) (negative : snakeDirection s b = false) :
    snakeMixed s x y = true := by
  have choices (p : GridPoint) (h : inSnakeSquare x y p) :
      p = ⟨x,y⟩ ∨ p = ⟨x+1,y⟩ ∨ p = ⟨x,y+1⟩ ∨ p = ⟨x+1,y+1⟩ := by
    rcases p with ⟨u,v⟩
    change (u = x ∨ u = x+1) ∧ (v = y ∨ v = y+1) at h
    rcases h with ⟨rfl | rfl,rfl | rfl⟩ <;> simp
  rcases choices a ha with rfl | rfl | rfl | rfl <;>
    rcases choices b hb with rfl | rfl | rfl | rfl <;>
    simp [snakeMixed,snakeCorners,positive,negative] at *

theorem snakeCover_recovers (s x y : Nat) (sBound : 3 ≤ s) (xBound : x < s+2) (yBound : y < 7)
    (ps : List GridPoint) (square : ∀ p ∈ ps, inSnakeSquare x y p)
    (positive : ∃ p ∈ ps, snakeDirection s p = true)
    (negative : ∃ p ∈ ps, snakeDirection s p = false) :
    (∀ p ∈ ps, snakeCap s p = false) ∧
      (∀ p ∈ ps, ∀ q ∈ ps, snakeDecode s p ≤ snakeDecode s q+1) := by
  obtain ⟨a,aMem,ha⟩ := positive
  obtain ⟨b,bMem,hb⟩ := negative
  have both := mixed_of_square (square a aMem) (square b bMem) ha hb
  exact ⟨fun p hp => (snakeSquare_decodes s x y sBound xBound yBound both p a
      (square p hp) (square a aMem)).1,
    fun p hp q hq => (snakeSquare_decodes s x y sBound xBound yBound both p q
      (square p hp) (square q hq)).2.2.1⟩

end TFNP.PlanarPath
