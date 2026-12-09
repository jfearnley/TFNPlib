import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRoute

/-! # A single routed arc has no branch or merge at a bend -/

namespace TFNP.PlanarPath

private theorem gridPoint_eq {p q : GridPoint} (same : p.x = q.x ∧ p.y = q.y) : p = q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  exact (GridPoint.mk.injEq ..).mpr same

theorem rawRouteEdge_out_unique {n i j : Nat} {p q r : GridPoint}
    (a : rawRouteEdge n i j p q = true) (b : rawRouteEdge n i j p r = true) : q = r := by
  apply gridPoint_eq
  have positive := verticalLane_pos n i j
  simp only [rawRouteEdge,segmentEdge,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at a b
  simp only [outgoingRow,incomingRow] at a b
  rcases a with ((⟨⟨_,_⟩,one | one⟩ | ⟨⟨_,_⟩,one | one⟩) | ⟨⟨_,_⟩,one | one⟩) | ⟨⟨_,_⟩,one | one⟩ <;>
    rcases b with ((⟨⟨_,_⟩,two | two⟩ | ⟨⟨_,_⟩,two | two⟩) | ⟨⟨_,_⟩,two | two⟩) | ⟨⟨_,_⟩,two | two⟩ <;>
    omega

theorem rawRouteEdge_in_unique {n i j : Nat} {p q r : GridPoint}
    (a : rawRouteEdge n i j q p = true) (b : rawRouteEdge n i j r p = true) : q = r := by
  apply gridPoint_eq
  have positive := verticalLane_pos n i j
  simp only [rawRouteEdge,segmentEdge,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at a b
  simp only [outgoingRow,incomingRow] at a b
  rcases a with ((⟨⟨_,_⟩,one | one⟩ | ⟨⟨_,_⟩,one | one⟩) | ⟨⟨_,_⟩,one | one⟩) | ⟨⟨_,_⟩,one | one⟩ <;>
    rcases b with ((⟨⟨_,_⟩,two | two⟩ | ⟨⟨_,_⟩,two | two⟩) | ⟨⟨_,_⟩,two | two⟩) | ⟨⟨_,_⟩,two | two⟩ <;>
    omega

end TFNP.PlanarPath
