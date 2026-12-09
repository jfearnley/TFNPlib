import TFNP.Reductions.EndOfLineToStrongSperner.TrackArcs
import TFNP.Reductions.EndOfLineToStrongSperner.TrackAlignment

/-! # An interior point has both directed ports of its straight track -/

namespace TFNP.PlanarPath

theorem rawOutgoing_port (x : EndOfLine.Instance) (p q : GridPoint) (d : Travel)
    (move : d.move p = some q) (edge : unseparatedRoute (x,p,q) = true) : rawToward x p d true = true := by
  simp only [rawToward,↓reduceIte,move,edge]

theorem rawIncoming_port (x : EndOfLine.Instance) (p q : GridPoint) (d : Travel)
    (move : d.move p = some q) (edge : unseparatedRoute (x,p,q) = true) : rawToward x q d false = true :=
  (rawToward_connected x p q d move).symm.trans (rawOutgoing_port x p q d move edge)

theorem eastTrack_ports (x : EndOfLine.Instance) (i j u : Nat) (arc : activeArc x i j = true)
    (lo : 0 < u) (hi : u < verticalLane (vertexCount x) i j) :
    ∀ outgoing : Bool, rawToward x ⟨u,outgoingRow i⟩ .east outgoing = true := by
  have along (a b : Nat) (step : a+1 = b) (upper : b ≤ verticalLane (vertexCount x) i j) :
      unseparatedRoute (x,⟨a,outgoingRow i⟩,⟨b,outgoingRow i⟩) = true := by
    apply unseparatedRoute_complete x i j _ _ arc
    have track : segmentEdge 0 (verticalLane (vertexCount x) i j) a b = true := by
      simp [segmentEdge,step,upper]
    simp [rawRouteEdge,track]
  intro direction
  cases direction
  · have step : u-1+1 = u := by omega
    exact rawIncoming_port x ⟨u-1,outgoingRow i⟩ _ .east (by simp [Travel.move,step])
      (along _ _ step hi.le)
  · exact rawOutgoing_port x _ ⟨u+1,outgoingRow i⟩ .east rfl (along _ _ rfl hi)

theorem westTrack_ports (x : EndOfLine.Instance) (i j u : Nat) (arc : activeArc x i j = true)
    (lo : 0 < u) (hi : u < verticalLane (vertexCount x) i j) :
    ∀ outgoing : Bool, rawToward x ⟨u,incomingRow j⟩ .west outgoing = true := by
  have along (a b : Nat) (step : b+1 = a) (upper : a ≤ verticalLane (vertexCount x) i j) :
      unseparatedRoute (x,⟨a,incomingRow j⟩,⟨b,incomingRow j⟩) = true := by
    apply unseparatedRoute_complete x i j _ _ arc
    have track : segmentEdge (verticalLane (vertexCount x) i j) 0 a b = true := by
      simp [segmentEdge,step,upper]
    simp [rawRouteEdge,track]
  intro direction
  cases direction
  · exact rawIncoming_port x ⟨u+1,incomingRow j⟩ _ .west (by simp [Travel.move])
      (along _ _ rfl hi)
  · have step : u-1+1 = u := by omega
    exact rawOutgoing_port x _ ⟨u-1,incomingRow j⟩ .west (by simp [Travel.move,lo.ne'])
      (along _ _ step hi.le)

private theorem lane_step (x : EndOfLine.Instance) (i j a b : Nat) (arc : activeArc x i j = true)
    (track : segmentEdge (outgoingRow i) (incomingRow j) a b = true) :
    unseparatedRoute (x,⟨verticalLane (vertexCount x) i j,a⟩,⟨verticalLane (vertexCount x) i j,b⟩) = true := by
  apply unseparatedRoute_complete x i j _ _ arc
  simp [rawRouteEdge,track]

theorem northTrack_ports (x : EndOfLine.Instance) (i j v : Nat) (arc : activeArc x i j = true)
    (lo : outgoingRow i < v) (hi : v < incomingRow j) :
    ∀ outgoing : Bool, rawToward x ⟨verticalLane (vertexCount x) i j,v⟩ .north outgoing = true := by
  intro direction
  cases direction
  · have step : v-1+1 = v := by omega
    have lower : outgoingRow i ≤ v-1 := by omega
    have edge := lane_step x i j (v-1) v arc (by simp [segmentEdge,step,lower,hi.le])
    exact rawIncoming_port x _ _ .north (by simp [Travel.move,step]) edge
  · have edge := lane_step x i j v (v+1) arc (by simp [segmentEdge,lo.le,hi])
    exact rawOutgoing_port x _ _ .north rfl edge

theorem southTrack_ports (x : EndOfLine.Instance) (i j v : Nat) (arc : activeArc x i j = true)
    (lo : incomingRow j < v) (hi : v < outgoingRow i) :
    ∀ outgoing : Bool, rawToward x ⟨verticalLane (vertexCount x) i j,v⟩ .south outgoing = true := by
  intro direction
  cases direction
  · have edge := lane_step x i j (v+1) v arc (by simp [segmentEdge,lo.le,hi])
    exact rawIncoming_port x _ _ .south (by simp [Travel.move]) edge
  · have positive : 0 < v := by omega
    have step : v-1+1 = v := by omega
    have lower : incomingRow j ≤ v-1 := by omega
    have edge := lane_step x i j v (v-1) arc (by simp [segmentEdge,step,lower,hi.le])
    exact rawOutgoing_port x _ _ .south (by simp [Travel.move,positive.ne']) edge

theorem crossingFlow_of_ports (x : EndOfLine.Instance) (p : GridPoint) (h v : Travel)
    (horizontal : h.isVertical = false) (vertical : v.isVertical = true)
    (sideways : ∀ flag, rawToward x p h flag = true)
    (upright : ∀ flag, rawToward x p v flag = true) : (crossingFlow x p).isSome = true := by
  have hOut := sideways true
  have hIn := sideways false
  have vOut := upright true
  have vIn := upright false
  cases h <;> cases v <;> simp only [Travel.isVertical,Bool.false_eq_true,reduceCtorEq] at horizontal vertical
  all_goals simp [crossingFlow,hOut,hIn,vOut,vIn]

end TFNP.PlanarPath
