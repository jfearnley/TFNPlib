import TFNP.Reductions.LeafToTwoDimensionalTucker.GridCorners

/-! # Matching the outer seams at the two ports of each Leaf vertex -/

namespace TFNP.LeafToTwoDimensionalTucker

open LocalOpt (unsigned)

def portConnected (x : Leaf.Instance) (v : Nat) (p : Port) : Bool :=
  let bits := vertexBits x v
  (portNeighbor x bits .outbound).isNone || (portNeighbor x bits p).isSome

private theorem isolatedRoutes_ports (v : Nat) (p : Port) :
    crosses (isolatedRoutes v) (crossesEast 1 (portRow v p)) = p.isOutbound ∧
    crosses (isolatedRoutes v) (crossesWest 1 (portRow v p)) = !p.isOutbound := by
  have column : 1 < portColumn v .outbound := by unfold portColumn; omega
  have rows : portRow v .outbound ≠ portRow v .inbound := by simp [portRow]
  cases p <;>
    simp [isolatedRoutes, crosses, crossesEast, crossesWest, reverseSegment, List.zip, vertexTile,
      column, rows, rows.symm, Port.isOutbound]

private theorem portRoutes_ports {x : Leaf.Instance} (valid : x.valid = true) {v : Nat}
    (p : Port) (inside : v < vertexCount x) :
    crosses (portRoutes x v p) (crossesEast 1 (portRow v p)) = (portConnected x v p && p.isOutbound) ∧
    crosses (portRoutes x v p) (crossesWest 1 (portRow v p)) = (portConnected x v p && !p.isOutbound) := by
  cases first : portNeighbor x (vertexBits x v) .outbound with
  | none => simpa [portRoutes, portConnected, first] using isolatedRoutes_ports v p
  | some neighbor =>
    cases edge : portNeighbor x (vertexBits x v) p with
    | none => simp [portRoutes, routesAtPort, portConnected, first, edge, crosses]
    | some w =>
      obtain ⟨wInside, different⟩ := neighbor_position valid inside edge
      rcases different.lt_or_gt with forward | backward
      · obtain ⟨east, west, _, _⟩ := edgeRoutes_ports forward wInside p (portFor x w (vertexBits x v))
        simpa [portRoutes, portConnected, first, routesAtPort, edge, unsigned_vertexBits inside, forward, vertexCount]
          using And.intro east west
      · obtain ⟨_, _, east, west⟩ := edgeRoutes_ports backward inside (portFor x w (vertexBits x v)) p
        simpa [portRoutes, portConnected, first, routesAtPort, edge, unsigned_vertexBits inside,
          Nat.not_lt_of_gt backward, vertexCount] using And.intro east west

theorem horizontalProfile_port {x : Leaf.Instance} (valid : x.valid = true) {v : Nat}
    (p : Port) (inside : v < vertexCount x) : horizontalProfile x 1 (portRow v p) =
      if portConnected x v p then (if p.isOutbound then .negativeFirst else .positiveFirst) else .empty := by
  obtain ⟨east, west⟩ := portRoutes_ports valid p inside
  simp only [horizontalProfile, rowRoutes, rowOwner_portRow inside, east, west]
  cases portConnected x v p <;> cases p <;> simp [Port.isOutbound]

private theorem vertexBits_zero (x : Leaf.Instance) : vertexBits x 0 = x.first.zero := by
  simp [vertexBits, Kuhn.writeSlot_eq, BooleanCircuit.zero, List.map_const']

private theorem vertexBits_ne_zero {x : Leaf.Instance} {v : Nat} (inside : v < vertexCount x) (nonzero : v ≠ 0) :
    vertexBits x v ≠ x.first.zero := by
  intro words
  have zeroFits : 0 < vertexCount x := Nat.two_pow_pos _
  rw [← vertexBits_zero] at words
  have eq := congrArg LocalOpt.unsigned words
  rw [unsigned_vertexBits inside, unsigned_vertexBits zeroFits] at eq
  exact nonzero eq

private theorem zeroInbound_disconnected {x : Leaf.Instance} (valid : x.valid = true) :
    portConnected x 0 .inbound = false := by
  simp only [Leaf.Instance.valid, Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨w, only⟩ := List.length_eq_one_iff.mp valid.2
  simp [portConnected, vertexBits_zero, portNeighbor, orderedNeighbors, only]

private theorem exposedInbound_disconnects {x : Leaf.Instance} {v : Nat} (inside : v < vertexCount x) (nonzero : v ≠ 0) :
    exposedInbound x (vertexBits x v) = !portConnected x v .inbound := by
  have distinct := vertexBits_ne_zero inside nonzero
  have different := beq_eq_false_iff_ne.mpr distinct
  simp only [exposedInbound, vertexBits_length, beq_self_eq_true, different, Bool.not_false, Bool.true_and,
    portConnected]
  cases portNeighbor x (vertexBits x v) .outbound <;> cases portNeighbor x (vertexBits x v) .inbound <;> rfl

theorem vertexRegion_right_profile {x : Leaf.Instance} (valid : x.valid = true) {v : Nat} (p : Port)
    (inside : v < vertexCount x) : HasProfile (vertexRegion x v p).label .right (horizontalProfile x 1 (portRow v p)) := by
  rw [horizontalProfile_port valid p inside]
  cases p with
  | outbound =>
    have present : portConnected x v .outbound = true := by
      cases neighbor : portNeighbor x (vertexBits x v) .outbound <;> simp [portConnected, neighbor]
    simp only [present, ↓reduceIte, Port.isOutbound, vertexRegion, beq_iff_eq]
    split
    · exact startTurnRight_profiles .right
    · exact upperPort_profiles .right
  | inbound =>
    by_cases zero : v = 0
    · subst v
      simp only [zeroInbound_disconnected valid, Bool.false_eq_true, ↓reduceIte,
        vertexRegion, beq_self_eq_true]
      exact blank_profile .right
    · have law := exposedInbound_disconnects inside zero
      cases connection : portConnected x v .inbound with
      | false =>
        simp only [vertexRegion, beq_iff_eq, zero, ↓reduceIte, law, connection, Bool.not_false,
          Bool.false_eq_true]
        exact exposedPort_profiles .right
      | true =>
        simp only [vertexRegion, beq_iff_eq, zero, ↓reduceIte, law, connection, Bool.not_true,
          Bool.false_eq_true, Port.isOutbound]
        exact lowerPort_profiles .right

private theorem vertexRegion_outbound_bottom (x : Leaf.Instance) (v : Nat) :
    HasProfile (vertexRegion x v .outbound).label .bottom (if v == 0 then .empty else .negativeFirst) := by
  simp only [vertexRegion]
  split
  · exact startTurnRight_profiles .bottom
  · exact upperPort_profiles .bottom

private theorem vertexRegion_inbound_top (x : Leaf.Instance) (v : Nat) :
    HasProfile (vertexRegion x v .inbound).label .top (if v == 0 then .empty else .negativeFirst) := by
  simp only [vertexRegion]
  split
  · exact blank_profile .top
  · split
    · exact exposedPort_profiles .top
    · exact lowerPort_profiles .top

theorem vertexPorts_noComplement (x : Leaf.Instance) (v : Nat) (i j : Fin tileWidth)
    (forward : AdjacentCoordinates i j) :
    (edgeLabel (vertexRegion x v .outbound).label .bottom i).opposite ≠
      edgeLabel (vertexRegion x v .inbound).label .top j :=
  seam_noComplement (vertexRegion_outbound_bottom x v) (vertexRegion_inbound_top x v) i j forward.1 forward.2

theorem startCorner_seam (i j : Fin tileWidth) (near : AdjacentCoordinates i j) :
    (edgeLabel startCorner .right i).opposite ≠ edgeLabel startTurnDown .left j :=
  seam_noComplement startCorner_wire (startTurnDown_profiles .left) i j near.1 near.2

theorem startTurns_seam (i j : Fin tileWidth) (near : AdjacentCoordinates i j) :
    (edgeLabel startTurnDown .bottom i).opposite ≠ edgeLabel startTurnRight .top j :=
  seam_noComplement (startTurnDown_profiles .bottom) (startTurnRight_profiles .top) i j near.1 near.2

end TFNP.LeafToTwoDimensionalTucker
