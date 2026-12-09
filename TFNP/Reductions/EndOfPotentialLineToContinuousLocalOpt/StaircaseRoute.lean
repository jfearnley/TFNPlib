import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.MeteredSubdivision
import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRoute

/-!
# An increasing graph gives directed northeast staircase segments

An increasing address places each vertex on the diagonal. A graph edge
first moves east from the tail to the target column, then north to the
head. The original endpoints stay on the diagonal. Along every step,
the sum of the two grid coordinates increases by one.

## References

Hubáček and Yogev, §5 of [Hardness of Continuous Local Search](https://eccc.weizmann.ac.il/report/2016/063/revision/1/download/),
use staircase paths in their continuous local optimum reduction.
-/

namespace TFNP.MeteredSubdivision

open PlanarPath

variable {α : Type}

def diagonal (index : Nat) : GridPoint := ⟨index,index⟩

def stepFrom (a b : Nat) (p q : GridPoint) : Prop :=
  (p.y = a ∧ q.y = a ∧ a ≤ p.x ∧ p.x+1 = q.x ∧ q.x ≤ b) ∨
  (p.x = b ∧ q.x = b ∧ a ≤ p.y ∧ p.y+1 = q.y ∧ q.y ≤ b)

def staircaseEdge (g : PotentialGraph α) (coordinate : α → Nat) (p q : GridPoint) : Prop :=
  ∃ a b, g.next a = some b ∧ stepFrom (coordinate a) (coordinate b) p q

theorem staircase_step_raises (g : PotentialGraph α) (coordinate : α → Nat) (p q : GridPoint)
    (edge : staircaseEdge g coordinate p q) : q.x+q.y = p.x+p.y+1 := by
  obtain ⟨a,b,ab,step⟩ := edge
  rcases step with ⟨_,_,_,_,_⟩ | ⟨_,_,_,_,_⟩ <;> omega

private theorem stepFrom_continues (a b : Nat) (p q : GridPoint) (go : stepFrom a b p q)
    (notEnd : q ≠ diagonal b) : ∃ r, stepFrom a b q r := by
  rcases go with ⟨_,qY,lower,higher,upper⟩ | ⟨_,qX,lower,higher,upper⟩
  · by_cases bend : q.x = b
    · have rises : a+1 ≤ b := by omega
      exact ⟨⟨b,a+1⟩,Or.inr ⟨bend,rfl,qY ▸ le_refl _,congrArg (·+1) qY,rises⟩⟩
    · have h : q.x+1 ≤ b := by omega
      exact ⟨⟨q.x+1,a⟩,Or.inl ⟨qY,rfl,by omega,rfl,h⟩⟩
  · have other : q.y ≠ b := by
      intro same
      apply notEnd
      rcases q with ⟨x,y⟩
      exact (GridPoint.mk.injEq ..).mpr ⟨qX,same⟩
    have h : q.y+1 ≤ b := by omega
    exact ⟨⟨b,q.y+1⟩,Or.inr ⟨qX,rfl,by omega,rfl,h⟩⟩

private theorem stepFrom_precedes (a b : Nat) (p q : GridPoint) (go : stepFrom a b p q)
    (notStart : p ≠ diagonal a) : ∃ r, stepFrom a b r p := by
  rcases go with ⟨pY,_,lower,higher,upper⟩ | ⟨pX,_,lower,higher,upper⟩
  · have other : p.x ≠ a := by
      intro same
      apply notStart
      rcases p with ⟨x,y⟩
      exact (GridPoint.mk.injEq ..).mpr ⟨same,pY⟩
    have h : a ≤ p.x-1 ∧ p.x-1+1 = p.x ∧ p.x ≤ b := by omega
    exact ⟨⟨p.x-1,a⟩,Or.inl ⟨rfl,pY,h.1,h.2.1,h.2.2⟩⟩
  · by_cases bend : p.y = a
    · have h : a ≤ b-1 ∧ b-1+1 = p.x ∧ p.x ≤ b := by omega
      exact ⟨⟨b-1,a⟩,Or.inl ⟨rfl,bend,h.1,h.2.1,h.2.2⟩⟩
    · have h : a ≤ p.y-1 ∧ p.y-1+1 = p.y ∧ p.y ≤ b := by omega
      exact ⟨⟨b,p.y-1⟩,Or.inr ⟨rfl,pX,h.1,h.2.1,h.2.2⟩⟩

theorem staircase_internal_degree (g : PotentialGraph α) (coordinate : α → Nat) (p : GridPoint)
    (offDiagonal : p.x ≠ p.y) : (∃ q, staircaseEdge g coordinate p q) ↔ (∃ q, staircaseEdge g coordinate q p) := by
  have other (n : Nat) : p ≠ diagonal n := by intro h; apply offDiagonal; rw [h]; rfl
  constructor
  · rintro ⟨q,a,b,ab,edge⟩
    obtain ⟨r,prev⟩ := stepFrom_precedes _ _ p q edge (other (coordinate a))
    exact ⟨r,a,b,ab,prev⟩
  · rintro ⟨q,a,b,ab,edge⟩
    obtain ⟨r,next⟩ := stepFrom_continues _ _ q p edge (other (coordinate b))
    exact ⟨r,a,b,ab,next⟩

theorem staircase_at_diagonal (g : PotentialGraph α) (coordinate : α → Nat) (injective : Function.Injective coordinate)
    (raises : ∀ a b, g.next a = some b → coordinate a < coordinate b) (a : α) :
    ((∃ q, staircaseEdge g coordinate (diagonal (coordinate a)) q) ↔ (g.next a).isSome = true) ∧
    ((∃ q, staircaseEdge g coordinate q (diagonal (coordinate a))) ↔ (g.prev a).isSome = true) := by
  constructor
  · constructor
    · rintro ⟨q,b,c,edge,chosen⟩
      rcases chosen with ⟨same,_,_,_,_⟩ | ⟨same,_,lo,step,hi⟩
      · have eq : a = b := injective same
        rw [eq,edge]
        rfl
      · change coordinate a = coordinate c at same
        change coordinate a+1 = q.y at step
        omega
    · intro seen
      cases edge : g.next a with
      | none => simp [edge] at seen
      | some b =>
        have h := raises a b edge
        exact ⟨⟨coordinate a+1,coordinate a⟩,a,b,edge,
          Or.inl ⟨rfl,rfl,Nat.le_refl _,rfl,h⟩⟩
  · constructor
    · rintro ⟨q,b,c,edge,chosen⟩
      rcases chosen with ⟨_,same,lo,step,hi⟩ | ⟨_,same,_,_,_⟩
      · change coordinate a = coordinate b at same
        change q.x+1 = coordinate a at step
        omega
      · have eq : a = c := injective same
        rw [eq,(g.inv b c).mp edge]
        rfl
    · intro seen
      cases edge : g.prev a with
      | none => simp [edge] at seen
      | some b =>
        have forward := (g.inv b a).mpr edge
        have h := raises b a forward
        have prev : coordinate b ≤ coordinate a-1 ∧ coordinate a-1+1 = coordinate a := by omega
        exact ⟨⟨coordinate a,coordinate a-1⟩,b,a,forward,
          Or.inr ⟨rfl,rfl,prev.1,prev.2,Nat.le_refl _⟩⟩

end TFNP.MeteredSubdivision
