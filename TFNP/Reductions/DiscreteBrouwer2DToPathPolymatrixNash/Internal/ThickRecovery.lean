import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid

/-! # Recover a source square from a trichromatic square of the padded grid -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid

open DiscreteBrouwer2D Kuhn

def squareColors (g : Instance) (x y : Nat) : List Color :=
  [color g x y, color g (x+1) y, color g x (y+1), color g (x+1) (y+1)]

theorem square_accepted (g : Instance) (valid : g.valid = true) (x y : Nat)
    (triple : hasAllColors (squareColors g x y) = true) :
    IsSolution g (.square (point g x y)) := by
  have xSuccessor : project (side g) (x+1) = project (side g) x + 1 := by
    rcases project_eq_or_succ (side g) x with eq | eq
    · have first : point g (x+1) y = point g x y := by simp [point, eq]
      have second : point g (x+1) (y+1) = point g x (y+1) := by simp [point, eq]
      simp only [squareColors, color, first, second] at triple
      generalize g.color (point g x y) = a at triple
      generalize g.color (point g x (y + 1)) = b at triple
      cases a <;> cases b <;> contradiction
    · exact eq
  have ySuccessor : project (side g) (y+1) = project (side g) y + 1 := by
    rcases project_eq_or_succ (side g) y with eq | eq
    · have first : point g x (y+1) = point g x y := by simp [point, eq]
      have second : point g (x+1) (y+1) = point g (x+1) y := by simp [point, eq]
      simp only [squareColors, color, first, second] at triple
      generalize g.color (point g x y) = a at triple
      generalize g.color (point g (x + 1) y) = b at triple
      cases a <;> cases b <;> contradiction
    · exact eq
  have xFits : project (side g) x + 1 < 2^g.axis.length := by
    rw [← xSuccessor, ← side_eq]
    exact index_in_side g (x+1)
  have yFits : project (side g) y + 1 < 2^g.axis.length := by
    rw [← ySuccessor, ← side_eq]
    exact index_in_side g (y+1)
  have notMax (z : Nat) (fits : project (side g) z + 1 < 2^g.axis.length) :
      (writeSlot (g.axis, project (side g) z)).all id = false := by
    rw [writeSlot_eq]
    by_contra! wrong
    have right : (encodeSlot g.axis.length (project (side g) z)).all id = true := by simpa using wrong
    have eq := (allTrue_iff _).mp right
    rw [encodeSlot_length, decodeSlot_encodeSlot _ _ (by omega)] at eq
    omega
  have xInc := next_writeSlot g.axis xFits
  have yInc := next_writeSlot g.axis yFits
  change (g.valid && _ && _ && !((point g x y).x.all id) && !((point g x y).y.all id) &&
    hasAllColors ((corners (point g x y)).map g.color)) = true
  simp only [point, valid, writeSlot_eq, encodeSlot_length, beq_self_eq_true, Bool.true_and]
  rw [← writeSlot_eq, ← writeSlot_eq]
  simp only [notMax x xFits, notMax y yFits, Bool.not_false, Bool.true_and]
  simpa only [squareColors, color, point, corners, List.map_cons, List.map_nil, xInc, yInc,
    ← xSuccessor, ← ySuccessor] using triple

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid
