import TFNP.Reductions.LeafToTwoDimensionalTucker.BoundarySeams

/-! # Vertical seams of the assembled tile grid -/

namespace TFNP.LeafToTwoDimensionalTucker

local notation "last" x => (tileCount (vertexCount x) - 1)

private theorem inbound_bottom (x : Leaf.Instance) (v : Nat) :
    HasProfile (vertexRegion x v .inbound).label .bottom .empty := by
  simp only [vertexRegion]
  split
  · exact blank_profile .bottom
  · split
    · exact exposedPort_profiles .bottom
    · exact lowerPort_profiles .bottom

private theorem outbound_top {x : Leaf.Instance} {v : Nat} (nonzero : v ≠ 0) :
    HasProfile (vertexRegion x v .outbound).label .top .empty := by
  simpa [vertexRegion, nonzero, GridTile.label] using! upperPort_profiles .top

private theorem reflectedProfile_vertical {x : Leaf.Instance} (valid : x.valid = true) {row : Nat}
    (reflected : 2 * vertexCount x + 1 ≤ row) (bottom : row < last x) :
    HasProfile (tileAt x 1 row).label .top .empty ∧ HasProfile (tileAt x 1 row).label .bottom .empty := by
  have positive : 0 < row := by omega
  have later := lastColumn_gt_one x
  refine ⟨?_, ?_⟩
  · simpa [WireProfiles.side, laneProfiles, positive.ne', verticalProfile_outsideLanes x 1 _ (Or.inl (by decide))] using
      tileAt_profiles valid (by decide : 0 < 1) positive later bottom (Or.inr reflected) .top
  · simpa [WireProfiles.side, laneProfiles, verticalProfile_outsideLanes x 1 _ (Or.inl (by decide))] using
      tileAt_profiles valid (by decide : 0 < 1) positive later bottom (Or.inr reflected) .bottom

private theorem vertexColumn_seam {x : Leaf.Instance} (valid : x.valid = true) {row : Nat} (interior : row < last x)
    (i j : Fin tileWidth) (near : AdjacentCoordinates i j) :
    (edgeLabel (tileAt x 1 row).label .bottom i).opposite ≠ edgeLabel (tileAt x 1 (row+1)).label .top j := by
  by_cases first : row = 0
  · subst row
    have zeroInside : 0 < vertexCount x := Nat.two_pow_pos _
    have tile := tileAt_port zeroInside .outbound
    change tileAt x 1 1 = .startTurnRight at tile
    change (edgeLabel startTurnDown .bottom i).opposite ≠ edgeLabel (tileAt x 1 1).label .top j
    rw [tile]
    exact startTurns_seam i j near
  · by_cases bottom : row + 1 = last x
    · have nPositive : 0 < vertexCount x := Nat.two_pow_pos _
      have reflected : 2 * vertexCount x + 1 ≤ row := by unfold tileCount at bottom; omega
      have below := bottomTile_top (x := x) (show 0 < 1 by decide)
      have above := (reflectedProfile_vertical valid reflected interior).2
      rw [bottom]
      exact seam_noComplement above below i j near.1 near.2
    · have lowerInside : row + 1 < last x := by omega
      by_cases reflected : 2 * vertexCount x + 1 ≤ row
      · exact seam_noComplement (reflectedProfile_vertical valid reflected interior).2
          (reflectedProfile_vertical valid (by omega) lowerInside).1 i j near.1 near.2
      · have ordinary : row < 2 * vertexCount x + 1 := by omega
        let v := (rowOwner (vertexCount x) row).2.1
        let p := (rowOwner (vertexCount x) row).2.2
        have vInside : v < vertexCount x := rowOwner_vertex_lt _ _ (Nat.two_pow_pos _)
        have placement : portRow v p = row := portRow_rowOwner (Nat.pos_of_ne_zero first) ordinary
        cases port : p with
        | outbound =>
          have upper : row = portRow v .outbound := by simpa only [port] using placement.symm
          have lower : row + 1 = portRow v .inbound := by rw [upper]; simp [portRow]
          rw [lower, upper, tileAt_port vInside, tileAt_port vInside]
          exact vertexPorts_noComplement x v i j near
        | inbound =>
          have upper : row = portRow v .inbound := by simpa only [port] using placement.symm
          have above : HasProfile (tileAt x 1 row).label .bottom .empty := by
            rw [upper, tileAt_port vInside]
            exact inbound_bottom x v
          have below : HasProfile (tileAt x 1 (row+1)).label .top .empty := by
            by_cases nextReflected : 2 * vertexCount x + 1 ≤ row + 1
            · exact (reflectedProfile_vertical valid nextReflected lowerInside).1
            · have lower : row + 1 = portRow (v+1) .outbound := by rw [upper]; simp [portRow]; omega
              have nextInside : v+1 < vertexCount x := by rw [lower, portRow] at nextReflected; omega
              rw [lower, tileAt_port nextInside]
              exact outbound_top (Nat.succ_ne_zero _)
          exact seam_noComplement above below i j near.1 near.2

private theorem ordinaryColumn_seam {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (later : 1 < column) (right : column < last x) (interior : row < last x)
    (i j : Fin tileWidth) (near : AdjacentCoordinates i j) :
    (edgeLabel (tileAt x column row).label .bottom i).opposite ≠ edgeLabel (tileAt x column (row+1)).label .top j := by
  have positive := Nat.zero_lt_of_lt later
  have openColumn : 1 < column ∨ 2*vertexCount x+1 ≤ row := Or.inl later
  by_cases top : row = 0
  · subst row
    have lower : 1 < last x := lastColumn_gt_one x
    have below := tileAt_profiles valid positive (Nat.succ_pos 0) right lower (Or.inl later) .top
    have matchBelow : HasProfile (tileAt x column 1).label .top .empty := by
      simpa [WireProfiles.side, laneProfiles, verticalProfile_top x valid] using below
    exact seam_noComplement (topTile_bottom later) matchBelow i j near.1 near.2
  · have rowPositive := Nat.pos_of_ne_zero top
    have above := tileAt_profiles valid positive rowPositive right interior openColumn .bottom
    by_cases bottom : row+1 = last x
    · have prev : row = (last x) - 1 := by omega
      have matchAbove : HasProfile (tileAt x column row).label .bottom .empty := by
        simpa [WireProfiles.side, laneProfiles, prev, verticalProfile_bottom x valid] using above
      rw [bottom]
      exact seam_noComplement matchAbove (bottomTile_top positive) i j near.1 near.2
    · have nextInside : row+1 < last x := by omega
      have below := tileAt_profiles valid positive (Nat.succ_pos _) right nextInside (Or.inl later) .top
      have matching : HasProfile (tileAt x column (row+1)).label .top (verticalProfile x column row) := by
        simpa [WireProfiles.side, laneProfiles] using below
      exact seam_noComplement above matching i j near.1 near.2

theorem tiles_vertical_seam {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (inGrid : column ≤ last x) (interior : row < last x) (i j : Fin tileWidth) (near : AdjacentCoordinates i j) :
    (edgeLabel (tileAt x column row).label .bottom i).opposite ≠ edgeLabel (tileAt x column (row+1)).label .top j := by
  by_cases left : column = 0
  · subst column
    exact leftColumn_vertical_seam interior i j near
  · by_cases first : column = 1
    · subst column
      exact vertexColumn_seam valid interior i j near
    · rcases lt_or_eq_of_le inGrid with right | rfl
      · exact ordinaryColumn_seam valid (by omega) right interior i j near
      · exact rightColumn_vertical_seam interior i j near

end TFNP.LeafToTwoDimensionalTucker
