import TFNP.Reductions.EndOfLineToStrongSperner.TrackPorts

/-! # A straight track has a unique direction on its own axis -/

namespace TFNP.PlanarPath

theorem rawToward_selects (x : EndOfLine.Instance) (p : GridPoint) (d : Travel) (outgoing : Bool)
    (port : rawToward x p d outgoing = true) :
    ∃ q, (if outgoing then d else d.flip).move p = some q ∧
      (if outgoing then unseparatedRoute (x,p,q) else unseparatedRoute (x,q,p)) = true := by
  unfold rawToward at port
  cases moves : (if outgoing then d else d.flip).move p with
  | none => simp only [moves] at port; contradiction
  | some q => exact ⟨q,rfl,by simpa only [moves] using port⟩

private theorem horizontal_positive_row (x : EndOfLine.Instance) (p q : GridPoint)
    (edge : unseparatedRoute (x,p,q) = true) (step : p.x+1 = q.x) :
    p.y = q.y ∧ p.y%6 = 0 := by
  obtain ⟨i,j,_,raw⟩ := unseparatedRoute_sound x p q edge
  obtain ⟨rows,track⟩ := horizontal_route_data _ _ _ _ _ raw (by omega)
  rcases track with ⟨out,_,_⟩ | ⟨_,wrong,_⟩
  · exact ⟨rows,by rw [out,outgoingRow]; omega⟩
  · omega

private theorem horizontal_negative_row (x : EndOfLine.Instance) (p q : GridPoint)
    (edge : unseparatedRoute (x,p,q) = true) (step : q.x+1 = p.x) :
    p.y = q.y ∧ p.y%6 = 3 := by
  obtain ⟨i,j,_,raw⟩ := unseparatedRoute_sound x p q edge
  obtain ⟨rows,track⟩ := horizontal_route_data _ _ _ _ _ raw (by omega)
  rcases track with ⟨_,wrong,_⟩ | ⟨into,_,_⟩
  · omega
  · exact ⟨rows,by rw [into,incomingRow]; omega⟩

private theorem move_west_step (p q : GridPoint) (move : Travel.west.move p = some q) : q.x+1 = p.x := by
  change (if p.x = 0 then none else some ⟨p.x-1,p.y⟩) = some q at move
  split at move
  · contradiction
  · rename_i nonzero
    have same : p.x-1 = q.x := congrArg GridPoint.x (Option.some.inj move)
    omega

private theorem move_south_step (p q : GridPoint) (move : Travel.south.move p = some q) :
    q.x = p.x ∧ q.y+1 = p.y := by
  change (if p.y = 0 then none else some ⟨p.x,p.y-1⟩) = some q at move
  split at move
  · contradiction
  · rename_i nonzero
    have e := Option.some.inj move
    have same : p.y-1 = q.y := congrArg GridPoint.y e
    exact ⟨(congrArg GridPoint.x e).symm,by omega⟩

theorem eastPort_row (x : EndOfLine.Instance) (p : GridPoint) (outgoing : Bool)
    (port : rawToward x p .east outgoing = true) : p.y%6 = 0 := by
  obtain ⟨q,move,edge⟩ := rawToward_selects x p .east outgoing port
  cases outgoing
  · have seen := horizontal_positive_row x q p edge (move_west_step p q move)
    exact seen.1 ▸ seen.2
  · exact (horizontal_positive_row x p q edge (congrArg GridPoint.x (Option.some.inj move))).2

theorem westPort_row (x : EndOfLine.Instance) (p : GridPoint) (outgoing : Bool)
    (port : rawToward x p .west outgoing = true) : p.y%6 = 3 := by
  obtain ⟨q,move,edge⟩ := rawToward_selects x p .west outgoing port
  cases outgoing
  · have seen := horizontal_negative_row x q p edge (congrArg GridPoint.x (Option.some.inj move))
    exact seen.1 ▸ seen.2
  · exact (horizontal_negative_row x p q edge (move_west_step p q move)).2

theorem horizontalPorts_unique (x : EndOfLine.Instance) (p : GridPoint) (outgoing : Bool)
    (east : rawToward x p .east outgoing = true) : rawToward x p .west outgoing = false := by
  apply Bool.eq_false_iff.mpr
  intro west
  have left := eastPort_row x p outgoing east
  have right := westPort_row x p outgoing west
  omega

private theorem verticalTrack_signs (x : EndOfLine.Instance) (p q r s : GridPoint)
    (first : unseparatedRoute (x,p,q) = true) (second : unseparatedRoute (x,r,s) = true)
    (north : p.y+1 = q.y) (south : s.y+1 = r.y) (column : p.x = r.x) : False := by
  obtain ⟨i,j,ij,rawNorth⟩ := unseparatedRoute_sound x p q first
  obtain ⟨a,b,ab,rawSouth⟩ := unseparatedRoute_sound x r s second
  have northData := (vertical_route_data _ _ _ _ _ rawNorth (by omega)).2
  have southData := (vertical_route_data _ _ _ _ _ rawSouth (by omega)).2
  obtain ⟨px,piece⟩ : p.x = verticalLane (vertexCount x) i j ∧
      segmentEdge (outgoingRow i) (incomingRow j) p.y q.y = true := by
    rcases northData with info | ⟨_,moves,_,_⟩
    · exact info
    · omega
  have nonzero : p.x ≠ 0 := px ▸ (verticalLane_pos ..).ne'
  obtain ⟨eqI,eqJ⟩ := vertical_lane_owner x i j a b p q r s ij ab rawNorth rawSouth
    (by omega) (by omega) column nonzero
  subst a
  subst b
  have piece' : segmentEdge (outgoingRow i) (incomingRow j) r.y s.y = true := by
    rcases southData with ⟨_,active⟩ | ⟨whereZero,_⟩
    · exact active
    · exact (nonzero (column.trans whereZero)).elim
  simp only [segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at piece piece'
  rcases piece with goes | goes <;> rcases piece' with back | back <;> omega

theorem verticalPorts_unique (x : EndOfLine.Instance) (p : GridPoint) (outgoing : Bool)
    (north : rawToward x p .north outgoing = true) : rawToward x p .south outgoing = false := by
  apply Bool.eq_false_iff.mpr
  intro south
  obtain ⟨q,move,first⟩ := rawToward_selects x p .north outgoing north
  obtain ⟨r,other,second⟩ := rawToward_selects x p .south outgoing south
  cases outgoing
  · have up := move_south_step p q move
    have down := Option.some.inj other
    have column := congrArg GridPoint.x down
    change p.x = r.x at column
    exact verticalTrack_signs x q p r p first second up.2 (congrArg GridPoint.y down)
      (up.1.trans column)
  · exact verticalTrack_signs x p q p r first second (congrArg GridPoint.y (Option.some.inj move))
      (move_south_step p r other).2 rfl

end TFNP.PlanarPath
