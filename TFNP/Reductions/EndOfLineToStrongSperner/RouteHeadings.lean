import TFNP.Reductions.EndOfLineToStrongSperner.RawRouteEndpoints
import TFNP.Reductions.EndOfLineToStrongSperner.SeparatedPlanarRoute

/-! # Match geometric headings to adjacent raw route edges -/

namespace TFNP.PlanarPath

private theorem move_east (p q : GridPoint) (hy : p.y = q.y) (hx : p.x+1 = q.x) :
    Travel.east.move p = some q := by
  cases p
  cases q
  simp_all [Travel.move]

private theorem move_north (p q : GridPoint) (hx : p.x = q.x) (hy : p.y+1 = q.y) :
    Travel.north.move p = some q := by
  cases p
  cases q
  simp_all [Travel.move]

theorem Travel.move_reverse (d : Travel) (p q : GridPoint) (moves : d.move p = some q) :
    d.flip.move q = some p := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  cases d <;> simp only [Travel.move,Travel.flip,Option.some.injEq,GridPoint.mk.injEq] at moves ⊢
  · rcases moves with ⟨rfl,rfl⟩
    simp
  · rcases moves with ⟨rfl,rfl⟩
    simp
  · split at moves
    · contradiction
    · simp only [Option.some.injEq,GridPoint.mk.injEq] at moves
      omega
  · split at moves
    · contradiction
    · simp only [Option.some.injEq,GridPoint.mk.injEq] at moves
      omega

theorem rawToward_connected (x : EndOfLine.Instance) (p q : GridPoint) (d : Travel)
    (step : d.move p = some q) : rawToward x p d true = rawToward x q d false := by
  unfold rawToward
  simp only [Bool.false_eq_true,↓reduceIte,step,d.move_reverse p q step]

private theorem rawEdge_moves (x : EndOfLine.Instance) (p q : GridPoint)
    (edge : unseparatedRoute (x,p,q) = true) : ∃ d : Travel, d.move p = some q := by
  obtain ⟨_,_,_,route⟩ := unseparatedRoute_sound x p q edge
  rcases rawRouteEdge_unit route with ⟨same,step⟩ | ⟨same,step⟩
  · rcases step with right | left
    · exact ⟨.east,move_east _ _ same right⟩
    · exact ⟨.west,Travel.move_reverse .east q p (move_east _ _ same.symm left)⟩
  · rcases step with up | down
    · exact ⟨.north,move_north _ _ same up⟩
    · exact ⟨.south,Travel.move_reverse .north q p (move_north _ _ same.symm down)⟩

theorem rawHeading_outgoing (x : EndOfLine.Instance) (p : GridPoint) :
    (rawHeading x p true).isSome = true ↔ hasRawOutgoing x p := by
  unfold rawHeading hasRawOutgoing
  constructor
  · intro chosen
    cases found : travelDirections.find? (fun d => rawToward x p d true) with
    | none => simp [found] at chosen
    | some d =>
      have edge := List.find?_some found
      unfold rawToward at edge
      simp only [↓reduceIte] at edge
      split at edge
      · contradiction
      · exact ⟨_,edge⟩
  · rintro ⟨q,edge⟩
    obtain ⟨d,move⟩ := rawEdge_moves x p q edge
    cases absent : travelDirections.find? (fun d => rawToward x p d true) with
    | some d => rfl
    | none =>
      have seen : d ∈ travelDirections := by cases d <;> simp [travelDirections]
      have rejected := List.find?_eq_none.mp absent d seen
      simp [rawToward,move,edge] at rejected

theorem rawHeading_incoming (x : EndOfLine.Instance) (p : GridPoint) :
    (rawHeading x p false).isSome = true ↔ hasRawIncoming x p := by
  unfold rawHeading hasRawIncoming
  constructor
  · intro chosen
    cases found : travelDirections.find? (fun d => rawToward x p d false) with
    | none => simp [found] at chosen
    | some d =>
      have edge := List.find?_some found
      unfold rawToward at edge
      simp only [Bool.false_eq_true,↓reduceIte] at edge
      split at edge
      · contradiction
      · exact ⟨_,edge⟩
  · rintro ⟨q,edge⟩
    obtain ⟨d,move⟩ := rawEdge_moves x q p edge
    have back := d.move_reverse q p move
    cases absent : travelDirections.find? (fun d => rawToward x p d false) with
    | some d => rfl
    | none =>
      have seen : d ∈ travelDirections := by cases d <;> simp [travelDirections]
      have rejected := List.find?_eq_none.mp absent d seen
      simp [rawToward,back,edge] at rejected

end TFNP.PlanarPath
