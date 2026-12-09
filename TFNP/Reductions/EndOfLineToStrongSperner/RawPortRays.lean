import TFNP.Reductions.EndOfLineToStrongSperner.AlignedTrackRays
import TFNP.Reductions.EndOfLineToStrongSperner.RawPortSelection

/-! # Keep an external raw edge across two steps from a crossing center -/

namespace TFNP.PlanarPath

private theorem rawRoute_ray (n i j : Nat) (p q r : GridPoint) (d : Travel) (outgoing : Bool)
    (xAligned : p.x%3 = 0) (yAligned : p.y%3 = 0) (positiveX : 0 < p.x) (positiveY : 0 < p.y)
    (first : d.move p = some q) (second : d.move q = some r)
    (edge : (if outgoing then rawRouteEdge n i j p q else rawRouteEdge n i j q p) = true) :
    (if outgoing then rawRouteEdge n i j q r else rawRouteEdge n i j r q) = true := by
  cases d
  · change some ⟨p.x+1,p.y⟩ = some q at first
    obtain rfl := (Option.some.inj first).symm
    change some ⟨p.x+2,p.y⟩ = some r at second
    obtain rfl := (Option.some.inj second).symm
    exact rawEast_ray n i j p outgoing xAligned edge
  · change some ⟨p.x,p.y+1⟩ = some q at first
    obtain rfl := (Option.some.inj first).symm
    change some ⟨p.x,p.y+2⟩ = some r at second
    obtain rfl := (Option.some.inj second).symm
    exact rawNorth_ray n i j p outgoing yAligned edge
  · change (if p.x = 0 then none else some ⟨p.x-1,p.y⟩) = some q at first
    rw [ite_eq_right positiveX.ne'] at first
    obtain rfl := (Option.some.inj first).symm
    have room : 1 < p.x := by omega
    have keep : p.x-1 ≠ 0 := by omega
    change (if p.x-1 = 0 then none else some ⟨p.x-1-1,p.y⟩) = some r at second
    rw [ite_eq_right keep,show p.x-1-1 = p.x-2 by omega] at second
    obtain rfl := (Option.some.inj second).symm
    exact rawWest_ray n i j p outgoing xAligned room edge
  · change (if p.y = 0 then none else some ⟨p.x,p.y-1⟩) = some q at first
    rw [ite_eq_right positiveY.ne'] at first
    obtain rfl := (Option.some.inj first).symm
    have room : 1 < p.y := by omega
    have keep : p.y-1 ≠ 0 := by omega
    change (if p.y-1 = 0 then none else some ⟨p.x,p.y-1-1⟩) = some r at second
    rw [ite_eq_right keep,show p.y-1-1 = p.y-2 by omega] at second
    obtain rfl := (Option.some.inj second).symm
    exact rawSouth_ray n i j p outgoing yAligned room edge

theorem rawToward_ray (x : EndOfLine.Instance) (p q r : GridPoint) (d : Travel) (outgoing : Bool)
    (xAligned : p.x%3 = 0) (yAligned : p.y%3 = 0) (positiveX : 0 < p.x) (positiveY : 0 < p.y)
    (first : (if outgoing then d else d.flip).move p = some q)
    (second : (if outgoing then d else d.flip).move q = some r)
    (edge : rawToward x p d outgoing = true) : rawToward x q d outgoing = true := by
  have seen := edge
  unfold rawToward at seen ⊢
  dsimp only at seen ⊢
  rw [first] at seen
  rw [second]
  cases outgoing
  · obtain ⟨i,j,arc,raw⟩ := unseparatedRoute_sound x q p seen
    exact unseparatedRoute_complete x i j r q arc
      (rawRoute_ray (vertexCount x) i j p q r d.flip false xAligned yAligned positiveX positiveY first second raw)
  · obtain ⟨i,j,arc,raw⟩ := unseparatedRoute_sound x p q seen
    exact unseparatedRoute_complete x i j q r arc
      (rawRoute_ray (vertexCount x) i j p q r d true xAligned yAligned positiveX positiveY first second raw)

end TFNP.PlanarPath
