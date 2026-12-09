import TFNP.Problems.Tucker.SignCluster
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RoundedLabel
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.SquareGeometry

/-! # Relate coordinate geometry to the two concrete Tucker checkers -/

namespace TFNP.StrongTuckerFolding

open PlanarPath

def attachLabel (input : Tucker.Instance × BooleanCircuit) : NDStrongTucker.Instance :=
  ⟨gridBounds input.1, input.2⟩

theorem attachLabel_shape (x : Tucker.Instance) (c : BooleanCircuit) : NDStrongTucker.validShape (attachLabel (x, c)) = true := by
  simp only [NDStrongTucker.validShape, NDStrongTucker.eightPositions, attachLabel, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, beq_iff_eq, gridBounds_length]
  exact ⟨by omega, gridBounds_seven x⟩

theorem attachedCoordinates (x : Tucker.Instance) (c : BooleanCircuit) (p : Bits) :
    Tucker.coordinates (attachLabel (x, c)) p = decodeSlots (gridBounds x) p := by
  change GridCoordinates.decode (attachLabel (x, c)).slotWidth (gridBounds x).length p = _
  rw [NDStrongTucker.slotWidth_eq_three (attachLabel_shape x c), decodeSlots_eq]

theorem sourceLayout {x : Tucker.Instance} (valid : x.valid .strongSquare = true) :
    x.bounds = [(squarePlan x).sourceLast, (squarePlan x).sourceLast] ∧ x.labeling.outputWidth = 2 := by
  simp only [Tucker.Instance.valid, Tucker.Variant.usesSquare, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨_, square⟩, _⟩, _⟩, outputs⟩ := valid
  obtain ⟨count, equal⟩ := square
  cases shape : x.bounds with
  | nil => simp [shape] at count
  | cons first rest =>
    cases rest with
    | nil => simp [shape] at count
    | cons second tail =>
      have empty : tail = [] := by simpa [shape] using count
      have same : first = second := by simpa [shape] using equal
      subst tail
      subst second
      exact ⟨by simp [squarePlan, shape], outputs.trans count⟩

theorem sourceCoordinates {x : Tucker.Instance} (valid : x.valid .strongSquare = true) (xy : Nat × Nat) :
    Tucker.coordinates x (sourceBits x xy) =
      [evenWidthDecode (squarePlan x).sourceLast xy.1, evenWidthDecode (squarePlan x).sourceLast xy.2] := by
  let last := (squarePlan x).sourceLast
  have shape := (sourceLayout valid).1
  have bound : last < 2 ^ (GridCoordinates.slotTicks x.bounds).length :=
    GridCoordinates.bound_fits (by rw [shape]; exact List.mem_cons_self)
  have items (a : Nat) : evenWidthDecode last a < 2 ^ (GridCoordinates.slotTicks x.bounds).length :=
    (min_le_left ..).trans_lt bound
  have width : x.slotWidth = (GridCoordinates.slotTicks x.bounds).length := (GridCoordinates.slotTicks_length _).symm
  change GridCoordinates.decode x.slotWidth x.bounds.length (sourceBits x xy) = _
  rw [width, show x.bounds.length = 2 by rw [shape]; rfl]
  exact GridCoordinates.decode_encode (GridCoordinates.slotTicks x.bounds) _ (by
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> exact items _)

theorem sourcePoint_valid {x : Tucker.Instance} (valid : x.valid .strongSquare = true) (xy : Nat × Nat) :
    Tucker.pointValid x (sourceBits x xy) = true := by
  have width : x.labeling.inputWidth = x.bounds.length * x.slotWidth := by
    simp only [Tucker.Instance.valid, Bool.and_eq_true, beq_iff_eq] at valid
    exact valid.1.2
  have shape := (sourceLayout valid).1
  have coords := sourceCoordinates valid xy
  simp only [Tucker.pointValid, Bool.and_eq_true, beq_iff_eq, coords]
  constructor
  · rw [width]
    unfold sourceBits
    rw [GridCoordinates.encode_length, GridCoordinates.slotTicks_length, show x.bounds.length = 2 by rw [shape]; rfl]
    rfl
  · rw [shape]
    simp [evenWidthDecode]

theorem sourcePoint_near {x : Tucker.Instance} (valid : x.valid .strongSquare = true) (p q : Nat × Nat)
    (pq : p.1 ≤ q.1 + 1 ∧ p.2 ≤ q.2 + 1) (qp : q.1 ≤ p.1 + 1 ∧ q.2 ≤ p.2 + 1) :
    Tucker.near x (sourceBits x p) (sourceBits x q) = true := by
  rw [Tucker.near, sourceCoordinates valid, sourceCoordinates valid]
  simp [evenWidthDecode_near _ _ _ pq.1, evenWidthDecode_near _ _ _ pq.2,
    evenWidthDecode_near _ _ _ qp.1, evenWidthDecode_near _ _ _ qp.2]

theorem sourcePoint_antipodal {x : Tucker.Instance} (valid : x.valid .strongSquare = true) (p : Nat × Nat)
    (withinX : p.1 ≤ evenWidthLast (squarePlan x).sourceLast)
    (withinY : p.2 ≤ evenWidthLast (squarePlan x).sourceLast)
    (edge : squareEdge (evenWidthLast (squarePlan x).sourceLast) p) :
    let last := (squarePlan x).sourceLast
    let wide := evenWidthLast last
    Tucker.antipodalPair x (sourceBits x p) (sourceBits x (wide - p.1, wide - p.2)) = true := by
  dsimp only
  let last := (squarePlan x).sourceLast
  let wide := evenWidthLast last
  have sameX : evenWidthDecode last p.1 + evenWidthDecode last (wide - p.1) = last :=
    (Nat.add_comm ..).trans (evenWidthDecode_reflect last p.1 withinX)
  have sameY : evenWidthDecode last p.2 + evenWidthDecode last (wide - p.2) = last :=
    (Nat.add_comm ..).trans (evenWidthDecode_reflect last p.2 withinY)
  rw [Tucker.antipodalPair, sourceCoordinates valid, sourceCoordinates valid]
  rw [(sourceLayout valid).1]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, Bool.and_true, List.any_cons,
    List.any_nil, Bool.or_false, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨sameX, sameY⟩, ?_⟩
  rcases edge with left | right | bottom | top
  · exact Or.inl (Or.inl (by rw [left]; exact evenWidthDecode_zero last))
  · exact Or.inl (Or.inr (by rw [right]; exact evenWidthDecode_last last))
  · exact Or.inr (Or.inl (by rw [bottom]; exact evenWidthDecode_zero last))
  · exact Or.inr (Or.inr (by rw [top]; exact evenWidthDecode_last last))

end TFNP.StrongTuckerFolding
