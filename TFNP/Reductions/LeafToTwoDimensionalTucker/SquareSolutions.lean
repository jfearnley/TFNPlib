import TFNP.Reductions.LeafToTwoDimensionalTucker.GridSolutions
import TFNP.Reductions.LeafToTwoDimensionalTucker.LabelProgram

/-! # Interpreting the answers returned by two-dimensional Tucker -/

namespace TFNP.LeafToTwoDimensionalTucker

private theorem squarePoint_fits {x : Leaf.Instance} {c : BooleanCircuit} {p : Bits}
    (valid : Tucker.pointValid (attachSquare (x, c)) p = true) :
    (squarePoint x p).1 ≤ gridBound x ∧ (squarePoint x p).2 ≤ gridBound x := by
  simp only [Tucker.pointValid, coordinates_squarePoint, Bool.and_eq_true] at valid
  simpa [attachSquare, squareBounds] using valid.2

private theorem squarePoint_near {x : Leaf.Instance} {c : BooleanCircuit} {p q : Bits}
    (near : Tucker.near (attachSquare (x, c)) p q = true) :
    AdjacentCoordinates (squarePoint x p).1 (squarePoint x q).1 ∧
      AdjacentCoordinates (squarePoint x p).2 (squarePoint x q).2 := by
  simpa [Tucker.near, coordinates_squarePoint, AdjacentCoordinates] using near

private theorem squarePoint_antipodal {x : Leaf.Instance} {c : BooleanCircuit} {p q : Bits}
    (anti : Tucker.antipodalPair (attachSquare (x, c)) p q = true) :
    ((squarePoint x q).1 = gridBound x - (squarePoint x p).1 ∧
      (squarePoint x q).2 = gridBound x - (squarePoint x p).2) ∧
    ((squarePoint x p).1 = 0 ∨ (squarePoint x p).2 = 0 ∨
      (squarePoint x p).1 = gridBound x ∨ (squarePoint x p).2 = gridBound x) := by
  simp only [Tucker.antipodalPair, coordinates_squarePoint] at anti
  simp [attachSquare, squareBounds] at anti
  obtain ⟨⟨sumColumn, sumRow⟩, boundary⟩ := anti
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  tauto

private theorem oppositeBits (p q : TileLabel) :
    (p.bits.headD false != q.bits.headD false && Tucker.labelIndex 2 p.bits == Tucker.labelIndex 2 q.bits) = true ↔
      p.opposite = q := by
  cases p <;> cases q <;> decide

private theorem opposite_squareLabels {x : Leaf.Instance} {c : BooleanCircuit} {p q : Bits}
    (left : c.eval p = labelBits (x, p)) (right : c.eval q = labelBits (x, q)) :
    Tucker.oppositeLabels (attachSquare (x, c)) .square p q = true ↔
      (gridLabel x (squarePoint x p).1 (squarePoint x p).2).opposite =
        gridLabel x (squarePoint x q).1 (squarePoint x q).2 := by
  simp only [Tucker.oppositeLabels, attachSquare, squareBounds, Tucker.Variant.usesSigns, Bool.false_eq_true,
    ↓reduceIte, List.length_cons, List.length_nil, Nat.reduceAdd, left, right]
  exact oppositeBits _ _

theorem recover_correct (x : Leaf.Instance) (c : BooleanCircuit) (answer : Tucker.Answer)
    (valid : x.valid = true) (squareValid : (attachSquare (x, c)).valid .square = true)
    (evaluates : ∀ p, Tucker.pointValid (attachSquare (x, c)) p = true → c.eval p = labelBits (x, p))
    (solution : Tucker.IsSolution .square (attachSquare (x, c)) answer) :
    Leaf.IsSolution x (recover (x, answer)) := by
  cases answer with
  | invalidInstance => simp [Tucker.IsSolution, Tucker.checkWith, squareValid] at solution
  | signCluster points => simp [Tucker.IsSolution, Tucker.checkWith, Tucker.Variant.usesSigns] at solution
  | boundaryViolation p q =>
    simp only [Tucker.IsSolution, Tucker.checkWith, squareValid, Bool.true_and, Bool.and_eq_true] at solution
    obtain ⟨⟨⟨⟨_, fitsP⟩, fitsQ⟩, anti⟩, different⟩ := solution
    obtain ⟨fitsColumn, fitsRow⟩ := squarePoint_fits fitsP
    obtain ⟨⟨column, row⟩, boundary⟩ := squarePoint_antipodal anti
    have law := gridLabel_antipodal valid fitsColumn fitsRow boundary
    have opposite := congrArg TileLabel.opposite law
    have twice (l : TileLabel) : l.opposite.opposite = l := by cases l <;> rfl
    rw [twice, ← column, ← row] at opposite
    have labels := (opposite_squareLabels (evaluates p fitsP) (evaluates q fitsQ)).mpr opposite
    simp [labels] at different
  | complementary p q =>
    simp only [Tucker.IsSolution, Tucker.checkWith, squareValid, Bool.true_and, Tucker.Variant.usesSigns,
      Bool.not_false, Bool.and_true, Bool.and_eq_true] at solution
    obtain ⟨⟨⟨⟨_, fitsP⟩, fitsQ⟩, near⟩, opposite⟩ := solution
    obtain ⟨fitsA, fitsB⟩ := squarePoint_fits fitsP
    obtain ⟨fitsC, fitsD⟩ := squarePoint_fits fitsQ
    obtain ⟨horizontal, vertical⟩ := squarePoint_near near
    have labels := (opposite_squareLabels (evaluates p fitsP) (evaluates q fitsQ)).mp opposite
    simpa only [recover, valid, ↓reduceIte] using
      gridLabel_complement_isLeaf valid horizontal vertical fitsA fitsB fitsC fitsD labels

end TFNP.LeafToTwoDimensionalTucker
