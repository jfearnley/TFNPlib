import TFNP.Reductions.EndOfLineToStrongSperner.TrackIntersections

/-! # Away from a crossing the port lookup selects the unique raw edge -/

namespace TFNP.PlanarPath

private theorem moved_on_axis (d : Travel) (p q : GridPoint) (move : d.move p = some q) :
    if d.isVertical then p.y ≠ q.y else p.x ≠ q.x := by
  cases d
  · change some ⟨p.x+1,p.y⟩ = some q at move
    have h : p.x+1 = q.x := congrArg GridPoint.x (Option.some.inj move)
    change p.x ≠ q.x
    omega
  · change some ⟨p.x,p.y+1⟩ = some q at move
    have h : p.y+1 = q.y := congrArg GridPoint.y (Option.some.inj move)
    change p.y ≠ q.y
    omega
  · change (if p.x = 0 then none else some ⟨p.x-1,p.y⟩) = some q at move
    change p.x ≠ q.x
    split at move
    · contradiction
    · have h : p.x-1 = q.x := congrArg GridPoint.x (Option.some.inj move)
      omega
  · change (if p.y = 0 then none else some ⟨p.x,p.y-1⟩) = some q at move
    change p.y ≠ q.y
    split at move
    · contradiction
    · have h : p.y-1 = q.y := congrArg GridPoint.y (Option.some.inj move)
      omega

private theorem moved_port (d : Travel) (p q : GridPoint) (outgoing : Bool)
    (move : (if outgoing then d else d.flip).move p = some q) :
    if d.isVertical then p.y ≠ q.y else p.x ≠ q.x := by
  cases outgoing
  · have h := moved_on_axis d.flip p q move
    cases d <;> exact h
  · exact moved_on_axis d p q move

private theorem same_axis (x : EndOfLine.Instance) (p : GridPoint) (d e : Travel) (outgoing : Bool)
    (kind : d.isVertical = e.isVertical) (first : rawToward x p d outgoing = true)
    (second : rawToward x p e outgoing = true) : d = e := by
  cases d <;> cases e <;> try rfl
  all_goals
    first
    | change false = true at kind; contradiction
    | change true = false at kind; contradiction
    | rw [horizontalPorts_unique x p outgoing first] at second; contradiction
    | rw [verticalPorts_unique x p outgoing first] at second; contradiction
    | rw [horizontalPorts_unique x p outgoing second] at first; contradiction
    | rw [verticalPorts_unique x p outgoing second] at first; contradiction

theorem rawPort_unique (x : EndOfLine.Instance) (p : GridPoint) (d e : Travel) (outgoing : Bool)
    (regular : crossingFlow x p = none) (first : rawToward x p d outgoing = true)
    (second : rawToward x p e outgoing = true) : d = e := by
  by_cases same : d.isVertical = e.isVertical
  · exact same_axis x p d e outgoing same first second
  · obtain ⟨q,dMove,edgeD⟩ := rawToward_selects x p d outgoing first
    obtain ⟨r,eMove,edgeE⟩ := rawToward_selects x p e outgoing second
    have dDiff := moved_port d p q outgoing dMove
    have eDiff := moved_port e p r outgoing eMove
    have crossed : (crossingFlow x p).isSome = true := by
      cases hd : d.isVertical <;> cases he : e.isVertical
      · exact (same (hd.trans he.symm)).elim
      · exact mixedTracks_crossing x p q r outgoing (by simpa only [hd,Bool.false_eq_true,↓reduceIte] using dDiff)
          (by simpa only [he,↓reduceIte] using eDiff) edgeD edgeE
      · exact mixedTracks_crossing x p r q outgoing (by simpa only [he,Bool.false_eq_true,↓reduceIte] using eDiff)
          (by simpa only [hd,↓reduceIte] using dDiff) edgeE edgeD
      · exact (same (hd.trans he.symm)).elim
    rw [regular] at crossed
    contradiction

theorem rawHeading_of_port (x : EndOfLine.Instance) (p : GridPoint) (d : Travel) (outgoing : Bool)
    (regular : crossingFlow x p = none) (seen : rawToward x p d outgoing = true) :
    rawHeading x p outgoing = some d := by
  unfold rawHeading
  cases found : travelDirections.find? (fun t => rawToward x p t outgoing) with
  | none =>
    have listed : d ∈ travelDirections := by cases d <;> simp [travelDirections]
    have missed := List.find?_eq_none.mp found d listed
    rw [seen] at missed
    contradiction
  | some e =>
    have selected := List.find?_some found
    exact congrArg some (rawPort_unique x p e d outgoing regular selected seen)

end TFNP.PlanarPath
