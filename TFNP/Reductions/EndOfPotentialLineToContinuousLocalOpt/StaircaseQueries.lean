import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseRoute

/-! # Query a staircase step using the address of one endpoint -/

namespace TFNP.MeteredSubdivision

open PlanarPath

variable {α : Type}

def horizontalStaircase (g : PotentialGraph α) (address : α → Nat) (read : Nat → Option α)
    (p q : GridPoint) : Bool :=
  match (read p.y).bind g.next with
  | none => false
  | some head => (q.y == p.y) && p.y ≤ p.x && (p.x+1 == q.x) && q.x ≤ address head

def verticalStaircase (g : PotentialGraph α) (address : α → Nat) (read : Nat → Option α)
    (p q : GridPoint) : Bool :=
  match (read p.x).bind g.prev with
  | none => false
  | some tail => (q.x == p.x) && address tail ≤ p.y && (p.y+1 == q.y) && q.y ≤ p.x

theorem staircaseStep_query (g : PotentialGraph α) (address : α → Nat) (read : Nat → Option α)
    (recovers : ∀ a, read (address a) = some a) (fits : ∀ n a, read n = some a → address a = n)
    (p q : GridPoint) :
    (horizontalStaircase g address read p q || verticalStaircase g address read p q) = true ↔
      staircaseEdge g address p q := by
  rw [Bool.or_eq_true]
  constructor
  · rintro (hor | vert)
    · unfold horizontalStaircase at hor
      cases atRow : read p.y with
      | none => simp only [atRow,Option.bind_none,Bool.false_eq_true] at hor
      | some tail =>
        cases edge : g.next tail with
        | none => simp only [atRow,Option.bind_some,edge,Bool.false_eq_true] at hor
        | some head =>
          have y := fits _ _ atRow
          simp only [atRow,Option.bind_some,edge,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hor
          exact ⟨tail,head,edge,Or.inl ⟨y.symm,hor.1.1.1.trans y.symm,y ▸ hor.1.1.2,hor.1.2,hor.2⟩⟩
    · unfold verticalStaircase at vert
      cases atCol : read p.x with
      | none => simp only [atCol,Option.bind_none,Bool.false_eq_true] at vert
      | some head =>
        cases edge : g.prev head with
        | none => simp only [atCol,Option.bind_some,edge,Bool.false_eq_true] at vert
        | some tail =>
          have x := fits _ _ atCol
          simp only [atCol,Option.bind_some,edge,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at vert
          exact ⟨tail,head,(g.inv tail head).mpr edge,
            Or.inr ⟨x.symm,vert.1.1.1.trans x.symm,vert.1.1.2,vert.1.2,x ▸ vert.2⟩⟩
  · rintro ⟨a,b,edge,hor | vert⟩
    · obtain ⟨row,endRow,lo,step,hi⟩ := hor
      left
      unfold horizontalStaircase
      rw [row,recovers a,Option.bind_some,edge]
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
      exact ⟨⟨⟨endRow,lo⟩,step⟩,hi⟩
    · obtain ⟨col,endCol,lo,step,hi⟩ := vert
      right
      unfold verticalStaircase
      rw [col,recovers b,Option.bind_some,(g.inv a b).mp edge]
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
      exact ⟨⟨⟨endCol,lo⟩,step⟩,hi⟩

end TFNP.MeteredSubdivision
