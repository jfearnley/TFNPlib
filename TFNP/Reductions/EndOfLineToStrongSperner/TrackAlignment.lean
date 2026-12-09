import TFNP.Reductions.EndOfLineToStrongSperner.CrossingTracks

/-! # The raw horizontal and vertical tracks occupy separate grid axes -/

namespace TFNP.PlanarPath

def Travel.isVertical : Travel → Bool
  | .north | .south => true
  | .east | .west => false

private theorem horizontal_aligned {n i j : Nat} (p q : GridPoint)
    (edge : rawRouteEdge n i j p q = true) (different : p.x ≠ q.x) : p.y%3 = 0 := by
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
  rcases edge with ((⟨⟨row,_⟩,_⟩ | ⟨⟨a,b⟩,_⟩) | ⟨⟨row,_⟩,_⟩) | ⟨⟨a,b⟩,_⟩
  · rw [row,outgoingRow]
    omega
  · exact (different (a.trans b.symm)).elim
  · rw [row,incomingRow]
    omega
  · exact (different (a.trans b.symm)).elim

private theorem vertical_aligned {n i j : Nat} (p q : GridPoint)
    (edge : rawRouteEdge n i j p q = true) (different : p.y ≠ q.y) : p.x%3 = 0 := by
  simp only [rawRouteEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at edge
  rcases edge with ((⟨⟨a,b⟩,_⟩ | ⟨⟨col,_⟩,_⟩) | ⟨⟨a,b⟩,_⟩) | ⟨⟨col,_⟩,_⟩
  · exact (different (a.trans b.symm)).elim
  · rw [col,verticalLane]
    omega
  · exact (different (a.trans b.symm)).elim
  · rw [col]

theorem rawOutgoing_aligned (x : EndOfLine.Instance) (p : GridPoint) (d : Travel)
    (edge : rawToward x p d true = true) : (if d.isVertical then p.x else p.y)%3 = 0 := by
  unfold rawToward at edge
  simp only [↓reduceIte] at edge
  cases step : d.move p with
  | none => simp [step] at edge
  | some q =>
    have onRoute : unseparatedRoute (x,p,q) = true := by simpa only [step] using edge
    obtain ⟨_,_,_,raw⟩ := unseparatedRoute_sound x p q onRoute
    rcases p with ⟨px,py⟩
    rcases q with ⟨qx,qy⟩
    cases d <;> simp only [Travel.isVertical, ↓reduceIte,Bool.false_eq_true,Travel.move,
      Option.some.injEq,GridPoint.mk.injEq] at step ⊢
    · apply horizontal_aligned _ _ raw
      exact fun same => Nat.succ_ne_self px (step.1.trans same.symm)
    · apply vertical_aligned _ _ raw
      exact fun same => Nat.succ_ne_self py (step.2.trans same.symm)
    · split at step
      · contradiction
      · simp only [Option.some.injEq,GridPoint.mk.injEq] at step
        apply horizontal_aligned _ _ raw
        change px ≠ qx
        omega
    · split at step
      · contradiction
      · simp only [Option.some.injEq,GridPoint.mk.injEq] at step
        apply vertical_aligned _ _ raw
        change py ≠ qy
        omega

theorem rawIncoming_aligned (x : EndOfLine.Instance) (p : GridPoint) (d : Travel)
    (edge : rawToward x p d false = true) : (if d.isVertical then p.x else p.y)%3 = 0 := by
  unfold rawToward at edge
  simp only [Bool.false_eq_true,↓reduceIte] at edge
  cases step : d.flip.move p with
  | none => simp [step] at edge
  | some q =>
    have back : d.move q = some p := by
      have rev := Travel.move_reverse d.flip p q step
      cases d <;> exact rev
    have seen := rawToward_connected x q p d back
    have inbound : rawToward x p d false = true := by
      simp only [rawToward,Bool.false_eq_true,↓reduceIte,step] at edge ⊢
      exact edge
    rw [inbound] at seen
    have aligns := rawOutgoing_aligned x q d seen
    rcases p with ⟨px,py⟩
    rcases q with ⟨qx,qy⟩
    cases d <;> simp only [Travel.isVertical,↓reduceIte,Bool.false_eq_true,Travel.move,
      Option.some.injEq,GridPoint.mk.injEq] at back aligns ⊢
    · simpa only [back.2] using aligns
    · simpa only [back.1] using aligns
    · split at back
      · contradiction
      · simp only [Option.some.injEq,GridPoint.mk.injEq] at back
        simpa only [back.2] using aligns
    · split at back
      · contradiction
      · simp only [Option.some.injEq,GridPoint.mk.injEq] at back
        simpa only [back.1] using aligns

theorem crossingFlow_aligned (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow)
    (crossing : crossingFlow x p = some flow) : p.x%3 = 0 ∧ p.y%3 = 0 := by
  obtain ⟨horizontal,vertical⟩ := crossingFlow_tracks x p flow crossing
  have v := rawOutgoing_aligned x p flow.vertical (vertical true)
  have h := rawOutgoing_aligned x p flow.horizontal (horizontal true)
  rcases flow with ⟨east,north⟩
  cases east <;> cases north <;> exact ⟨v,h⟩

end TFNP.PlanarPath
