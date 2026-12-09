import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseRoute
import TFNP.Reductions.EndOfLineToStrongSperner.SeparatedPlanarRoute

/-! # The four arms at a raw staircase crossing -/

namespace TFNP.MeteredSubdivision

open PlanarPath

variable {α : Type}

def eastArm (g : PotentialGraph α) (address : α → Nat) (p : GridPoint) : Prop :=
  ∃ a b, g.next a = some b ∧ p.y = address a ∧ address a ≤ p.x ∧ p.x < address b

def westArm (g : PotentialGraph α) (address : α → Nat) (p : GridPoint) : Prop :=
  ∃ a b, g.next a = some b ∧ p.y = address a ∧ address a < p.x ∧ p.x ≤ address b

def northArm (g : PotentialGraph α) (address : α → Nat) (p : GridPoint) : Prop :=
  ∃ a b, g.next a = some b ∧ p.x = address b ∧ address a ≤ p.y ∧ p.y < address b

def southArm (g : PotentialGraph α) (address : α → Nat) (p : GridPoint) : Prop :=
  ∃ a b, g.next a = some b ∧ p.x = address b ∧ address a < p.y ∧ p.y ≤ address b

theorem staircase_outgoing_arms (g : PotentialGraph α) (address : α → Nat) (p : GridPoint) :
    (∃ q, staircaseEdge g address p q) ↔ eastArm g address p ∨ northArm g address p := by
  constructor
  · rintro ⟨q,a,b,edge,hor | vert⟩
    · exact Or.inl ⟨a,b,edge,hor.1,hor.2.2.1,by obtain ⟨_,_,_,_,_⟩ := hor; omega⟩
    · exact Or.inr ⟨a,b,edge,vert.1,vert.2.2.1,by obtain ⟨_,_,_,_,_⟩ := vert; omega⟩
  · rintro (⟨a,b,edge,row,start,before⟩ | ⟨a,b,edge,column,start,before⟩)
    · exact ⟨⟨p.x+1,p.y⟩,a,b,edge,Or.inl ⟨row,row,start,rfl,before⟩⟩
    · exact ⟨⟨p.x,p.y+1⟩,a,b,edge,Or.inr ⟨column,column,start,rfl,before⟩⟩

theorem staircase_incoming_arms (g : PotentialGraph α) (address : α → Nat) (p : GridPoint) :
    (∃ q, staircaseEdge g address q p) ↔ westArm g address p ∨ southArm g address p := by
  constructor
  · rintro ⟨q,a,b,edge,hor | vert⟩
    · exact Or.inl ⟨a,b,edge,hor.2.1,by obtain ⟨_,_,_,_,_⟩ := hor; omega,hor.2.2.2.2⟩
    · exact Or.inr ⟨a,b,edge,vert.2.1,by obtain ⟨_,_,_,_,_⟩ := vert; omega,vert.2.2.2.2⟩
  · rintro (⟨a,b,edge,row,after,stop⟩ | ⟨a,b,edge,column,after,stop⟩)
    · have previous : address a ≤ p.x-1 ∧ p.x-1+1 = p.x := by omega
      exact ⟨⟨p.x-1,p.y⟩,a,b,edge,Or.inl ⟨row,row,previous.1,previous.2,stop⟩⟩
    · have previous : address a ≤ p.y-1 ∧ p.y-1+1 = p.y := by omega
      exact ⟨⟨p.x,p.y-1⟩,a,b,edge,Or.inr ⟨column,column,previous.1,previous.2,stop⟩⟩

/-- Two outgoing arms occur exactly at the points with two incoming arms.
An east-to-north bend of a single wire cannot coincide with a crossing. -/
theorem staircase_crossing_arms (g : PotentialGraph α) (address : α → Nat)
    (distinct : Function.Injective address) (p : GridPoint) :
    eastArm g address p ∧ northArm g address p ↔ westArm g address p ∧ southArm g address p := by
  constructor
  · rintro ⟨⟨a,b,ac,row,west,east⟩,⟨c,d,cd,column,south,north⟩⟩
    have realSouth : address c < p.y := by
      by_contra! no
      have same : a = c := distinct (by omega)
      subst c
      have targets : b = d := Option.some.inj (ac.symm.trans cd)
      rw [targets] at east
      omega
    exact ⟨⟨a,b,ac,row,by omega,east.le⟩,⟨c,d,cd,column,realSouth,north.le⟩⟩
  · rintro ⟨⟨a,b,ab,row,west,east⟩,⟨c,d,cd,column,south,north⟩⟩
    have realEast : p.x < address b := by
      by_contra! no
      have same : b = d := distinct (by omega)
      subst d
      have origins : a = c := Option.some.inj (((g.inv a b).mp ab).symm.trans ((g.inv c b).mp cd))
      rw [origins] at row
      omega
    exact ⟨⟨a,b,ab,row,west.le,realEast⟩,⟨c,d,cd,column,south.le,by omega⟩⟩

/-- The shared crossing gadget also preserves east-or-north motion when both
of its incoming tracks have increasing coordinates. -/
theorem staircase_crossing_step (p q : CrossingPoint) (step : advance ⟨true,true⟩ p = some q) :
    ((portDelta q).1 = (portDelta p).1+1 ∧ (portDelta q).2 = (portDelta p).2) ∨
      ((portDelta q).1 = (portDelta p).1 ∧ (portDelta q).2 = (portDelta p).2+1) := by
  revert step
  rcases p with ⟨⟨a,b⟩⟩ | ⟨a,b⟩ <;> rcases q with ⟨⟨c,d⟩⟩ | ⟨c,d⟩ <;>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

end TFNP.MeteredSubdivision
