import TFNP.Reductions.EndOfLineToStrongSperner.Crossing

/-!
# Coordinate routes for the succinct planar grid

An arc has one private vertical lane. The two horizontal lanes belong
to its source and target respectively, and the final vertical segment
returns to the target on the left boundary. The lane and row addresses
can be decoded from a queried coordinate.

## References

Chen and Deng, Definition 6 of
[On the Complexity of 2D Discrete Fixed Point Problem](https://eccc.weizmann.ac.il/report/2006/037/download/).
-/

namespace TFNP.PlanarPath

open PTime.Encoding

structure GridPoint where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr, BinaryEncoding

def base (v : Nat) : GridPoint := ⟨0,6*v⟩

def outgoingRow (v : Nat) : Nat := 6*v

def incomingRow (v : Nat) : Nat := 6*v+3

def laneIndex (n i j : Nat) : Nat := n*i+j

def verticalLane (n i j : Nat) : Nat := 3*(laneIndex n i j+1)

def laneEnds (n col : Nat) : Nat × Nat :=
  let index := col/3-1
  (index/n,index%n)

theorem verticalLane_pos (n i j : Nat) : 0 < verticalLane n i j := by
  unfold verticalLane
  omega

theorem laneEnds_verticalLane (n i j : Nat) (inside : j < n) :
    laneEnds n (verticalLane n i j) = (i,j) := by
  have yes : 0 < n := Nat.zero_lt_of_lt inside
  have decode : verticalLane n i j / 3 - 1 = n*i+j := by
    unfold verticalLane laneIndex
    omega
  simp only [laneEnds,decode,Nat.mul_add_div yes, Nat.mul_add_mod]
  rw [Nat.div_eq_of_lt inside,Nat.mod_eq_of_lt inside,Nat.add_zero]

theorem verticalLane_injective {n a b i j : Nat} (hb : b < n) (hj : j < n)
    (same : verticalLane n a b = verticalLane n i j) : a = i ∧ b = j := by
  have decoded := congrArg (laneEnds n) same
  rw [laneEnds_verticalLane _ _ _ hb,laneEnds_verticalLane _ _ _ hj] at decoded
  exact Prod.mk.inj decoded

theorem outgoingRow_ne_incomingRow (i j : Nat) : outgoingRow i ≠ incomingRow j := by
  unfold outgoingRow incomingRow
  omega

def bends (n i j : Nat) : List GridPoint :=
  let col := verticalLane n i j
  [base i,⟨col,outgoingRow i⟩,⟨col,incomingRow j⟩,⟨0,incomingRow j⟩,base j]

def unitHorizontal (p q : GridPoint) : Prop := p.y = q.y ∧ (p.x+1 = q.x ∨ q.x+1 = p.x)

def unitVertical (p q : GridPoint) : Prop := p.x = q.x ∧ (p.y+1 = q.y ∨ q.y+1 = p.y)

/-- On a directed segment, a positive step begins at the tail and
advances up to the head. A negative step reverses both inequalities. -/
def segmentEdge (tail head a b : Nat) : Bool :=
  (tail ≤ a && a+1 == b && b ≤ head) || (head ≤ b && b+1 == a && a ≤ tail)

def rawRouteEdge (n i j : Nat) (p q : GridPoint) : Bool :=
  let col := verticalLane n i j
  (p.y == outgoingRow i && q.y == outgoingRow i && segmentEdge 0 col p.x q.x) ||
  (p.x == col && q.x == col && segmentEdge (outgoingRow i) (incomingRow j) p.y q.y) ||
  (p.y == incomingRow j && q.y == incomingRow j && segmentEdge col 0 p.x q.x) ||
  (p.x == 0 && q.x == 0 && segmentEdge (incomingRow j) (outgoingRow j) p.y q.y)

theorem rawRouteEdge_unit {n i j : Nat} {p q : GridPoint} (edge : rawRouteEdge n i j p q = true) :
    unitHorizontal p q ∨ unitVertical p q := by
  simp only [rawRouteEdge,segmentEdge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at edge
  rcases edge with ((out | lane) | into) | stem
  · exact Or.inl ⟨out.1.1.trans out.1.2.symm,out.2.imp (·.1.2) (·.1.2)⟩
  · exact Or.inr ⟨lane.1.1.trans lane.1.2.symm,lane.2.imp (·.1.2) (·.1.2)⟩
  · exact Or.inl ⟨into.1.1.trans into.1.2.symm,into.2.imp (·.1.2) (·.1.2)⟩
  · exact Or.inr ⟨stem.1.1.trans stem.1.2.symm,stem.2.imp (·.1.2) (·.1.2)⟩

ptime_compile verticalLane
ptime_compile laneEnds
ptime_compile rawRouteEdge

end TFNP.PlanarPath
