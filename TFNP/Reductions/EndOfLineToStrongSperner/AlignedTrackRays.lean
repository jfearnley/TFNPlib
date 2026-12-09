import TFNP.Reductions.EndOfLineToStrongSperner.TrackArcs
import TFNP.Reductions.EndOfLineToStrongSperner.TrackExtension

/-! # A straight arm continues across the seam of a crossing chart -/

namespace TFNP.PlanarPath

private theorem incomingAbove {a b k : Nat} (aAligned : a%3 = 0) (kAligned : k%3 = 0)
    (step : segmentEdge a b (k+1) k = true) : segmentEdge a b (k+2) (k+1) = true := by
  simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at step ⊢
  rcases step with ⟨⟨_,wrong⟩,_⟩ | ⟨⟨lo,_⟩,hi⟩
  · omega
  · exact Or.inr ⟨⟨by omega,True.intro⟩,by omega⟩

private theorem incomingBelow {a b k : Nat} (aAligned : a%3 = 0) (kAligned : k%3 = 0) (room : 1 < k)
    (step : segmentEdge a b (k-1) k = true) : segmentEdge a b (k-2) (k-1) = true := by
  simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at step ⊢
  rcases step with ⟨⟨lo,_⟩,hi⟩ | ⟨⟨_,wrong⟩,_⟩
  · exact Or.inl ⟨⟨by omega,by omega⟩,by omega⟩
  · omega

theorem rawEast_ray (n i j : Nat) (p : GridPoint) (outgoing : Bool) (aligned : p.x%3 = 0)
    (edge : (if outgoing then rawRouteEdge n i j p ⟨p.x+1,p.y⟩ else rawRouteEdge n i j ⟨p.x+1,p.y⟩ p) = true) :
    (if outgoing then rawRouteEdge n i j ⟨p.x+1,p.y⟩ ⟨p.x+2,p.y⟩
      else rawRouteEdge n i j ⟨p.x+2,p.y⟩ ⟨p.x+1,p.y⟩) = true := by
  cases outgoing
  · have lane : verticalLane n i j % 3 = 0 := by unfold verticalLane; omega
    have data := (horizontal_route_data n i j ⟨p.x+1,p.y⟩ p edge (Nat.succ_ne_self _)).2
    rcases data with ⟨_,wrong,_⟩ | ⟨row,_,fits⟩
    · change p.x+1+1 = p.x at wrong
      omega
    · change p.y = incomingRow j at row
      change p.x+1 ≤ verticalLane n i j at fits
      have upper : p.x+2 ≤ verticalLane n i j := by omega
      simp [rawRouteEdge,segmentEdge,row,upper]
  · exact rawRouteEdge_extends_east n i j p aligned edge

theorem rawWest_ray (n i j : Nat) (p : GridPoint) (outgoing : Bool) (aligned : p.x%3 = 0) (room : 1 < p.x)
    (edge : (if outgoing then rawRouteEdge n i j p ⟨p.x-1,p.y⟩ else rawRouteEdge n i j ⟨p.x-1,p.y⟩ p) = true) :
    (if outgoing then rawRouteEdge n i j ⟨p.x-1,p.y⟩ ⟨p.x-2,p.y⟩
      else rawRouteEdge n i j ⟨p.x-2,p.y⟩ ⟨p.x-1,p.y⟩) = true := by
  cases outgoing
  · have different : p.x-1 ≠ p.x := by omega
    have data := (horizontal_route_data n i j ⟨p.x-1,p.y⟩ p edge different).2
    rcases data with ⟨row,_,fits⟩ | ⟨_,wrong,_⟩
    · change p.y = outgoingRow i at row
      have upper : p.x-1 ≤ verticalLane n i j := by omega
      have step : p.x-2+1 = p.x-1 := by omega
      simp [rawRouteEdge,segmentEdge,row,upper,step]
    · change p.x+1 = p.x-1 at wrong
      omega
  · exact (rawRouteEdge_extends_west n i j p aligned (by omega) edge).2

theorem rawNorth_ray (n i j : Nat) (p : GridPoint) (outgoing : Bool) (aligned : p.y%3 = 0)
    (edge : (if outgoing then rawRouteEdge n i j p ⟨p.x,p.y+1⟩ else rawRouteEdge n i j ⟨p.x,p.y+1⟩ p) = true) :
    (if outgoing then rawRouteEdge n i j ⟨p.x,p.y+1⟩ ⟨p.x,p.y+2⟩
      else rawRouteEdge n i j ⟨p.x,p.y+2⟩ ⟨p.x,p.y+1⟩) = true := by
  cases outgoing
  · have data := (vertical_route_data n i j ⟨p.x,p.y+1⟩ p edge (Nat.succ_ne_self _)).2
    rcases data with ⟨col,segment⟩ | ⟨col,_,lo,hi⟩
    · change p.x = verticalLane n i j at col
      have aAligned : outgoingRow i % 3 = 0 := by unfold outgoingRow; omega
      have continued := incomingAbove aAligned aligned segment
      simp [rawRouteEdge,col,continued]
    · change p.x = 0 at col
      change p.y+1 ≤ incomingRow j at hi
      have aAligned : incomingRow j % 3 = 0 := by unfold incomingRow; omega
      have upper : p.y+2 ≤ incomingRow j := by omega
      have lower : outgoingRow j ≤ p.y+1 := by omega
      simp [rawRouteEdge,segmentEdge,col,upper,lower]
  · exact rawRouteEdge_extends_north n i j p aligned edge

theorem rawSouth_ray (n i j : Nat) (p : GridPoint) (outgoing : Bool) (aligned : p.y%3 = 0) (room : 1 < p.y)
    (edge : (if outgoing then rawRouteEdge n i j p ⟨p.x,p.y-1⟩ else rawRouteEdge n i j ⟨p.x,p.y-1⟩ p) = true) :
    (if outgoing then rawRouteEdge n i j ⟨p.x,p.y-1⟩ ⟨p.x,p.y-2⟩
      else rawRouteEdge n i j ⟨p.x,p.y-2⟩ ⟨p.x,p.y-1⟩) = true := by
  cases outgoing
  · have different : p.y-1 ≠ p.y := by omega
    have data := (vertical_route_data n i j ⟨p.x,p.y-1⟩ p edge different).2
    rcases data with ⟨col,segment⟩ | ⟨_,wrong,_,_⟩
    · change p.x = verticalLane n i j at col
      have aAligned : outgoingRow i % 3 = 0 := by unfold outgoingRow; omega
      have continued := incomingBelow aAligned aligned room segment
      simp [rawRouteEdge,col,continued]
    · change p.y+1 = p.y-1 at wrong
      omega
  · exact (rawRouteEdge_extends_south n i j p aligned (by omega) edge).2

end TFNP.PlanarPath
