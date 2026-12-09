import TFNP.Problems.EndOfPotentialLine

/-!
# Subdivide an increasing edge into unit potential increments

Each existing vertex retains its potential. An interior vertex stores
the original tail and a potential strictly between the endpoints.
Invalid interior coordinates have no edges.

## References

Fearnley, Gordon, Mehta and Savani, Appendix A.2 of
[Unique End of Potential Line](https://arxiv.org/pdf/1811.03841).
-/

namespace TFNP.MeteredSubdivision

structure PotentialGraph (α : Type) where
  next : α → Option α
  prev : α → Option α
  potential : α → Nat
  inv : ∀ a b, next a = some b ↔ prev b = some a
  increase : ∀ a b, next a = some b → potential a < potential b

inductive Vertex (α : Type) where
  | original (a : α)
  | between (tail : α) (clock : Nat)
  deriving DecidableEq, Repr

variable {α : Type}

def directionNext (g : PotentialGraph α) : Vertex α → Option (Vertex α)
  | .original a => (g.next a).map fun b =>
      if g.potential a + 1 = g.potential b then .original b else .between a (g.potential a+1)
  | .between a i => (g.next a).bind fun b =>
      if g.potential a < i ∧ i < g.potential b then
        some (if i+1 = g.potential b then .original b else .between a (i+1))
      else none

def directionPrev (g : PotentialGraph α) : Vertex α → Option (Vertex α)
  | .original b => (g.prev b).map fun a =>
      if g.potential a+1 = g.potential b then .original a else .between a (g.potential b-1)
  | .between a i => (g.next a).bind fun b =>
      if g.potential a < i ∧ i < g.potential b then
        some (if g.potential a+1 = i then .original a else .between a (i-1))
      else none

def newPotential (g : PotentialGraph α) : Vertex α → Nat
  | .original a => g.potential a
  | .between _ i => i

theorem forward_backward (g : PotentialGraph α) (p q : Vertex α)
    (forward : directionNext g p = some q) : directionPrev g q = some p := by
  cases p with
  | original a =>
    cases edge : g.next a with
    | none => simp [directionNext,edge] at forward
    | some b =>
      have inverse := (g.inv a b).mp edge
      have rise := g.increase a b edge
      by_cases immediately : g.potential a+1 = g.potential b
      · have eq : q = .original b := by simpa [directionNext,edge,immediately] using forward.symm
        subst q
        simp [directionPrev,inverse,immediately]
      · have eq : q = .between a (g.potential a+1) := by simpa [directionNext,edge,immediately] using forward.symm
        subst q
        have iBound : g.potential a < g.potential a+1 ∧ g.potential a+1 < g.potential b := by omega
        simp [directionPrev,edge,iBound]
  | between a i =>
    cases edge : g.next a with
    | none => simp [directionNext,edge] at forward
    | some b =>
      by_cases interval : g.potential a < i ∧ i < g.potential b
      · by_cases last : i+1 = g.potential b
        · have eq : q = .original b := by simpa [directionNext,edge,interval,last] using forward.symm
          subst q
          have inverse := (g.inv a b).mp edge
          have notSmall : g.potential a+1 ≠ g.potential b := by omega
          rw [directionPrev,inverse]
          simp [notSmall,show g.potential b-1 = i by omega]
        · have eq : q = .between a (i+1) := by simpa [directionNext,edge,interval,last] using forward.symm
          subst q
          have iBound : g.potential a < i+1 ∧ i+1 < g.potential b := by omega
          have notFirst : g.potential a ≠ i := by omega
          simp [directionPrev,edge,iBound,notFirst]
      · simp [directionNext,edge,interval] at forward

theorem backward_forward (g : PotentialGraph α) (p q : Vertex α)
    (backward : directionPrev g q = some p) : directionNext g p = some q := by
  cases q with
  | original b =>
    cases reverseEdge : g.prev b with
    | none => simp [directionPrev,reverseEdge] at backward
    | some a =>
      have edge := (g.inv a b).mpr reverseEdge
      have rise := g.increase a b edge
      by_cases immediately : g.potential a+1 = g.potential b
      · have eq : p = .original a := by simpa [directionPrev,reverseEdge,immediately] using backward.symm
        subst p
        simp [directionNext,edge,immediately]
      · have eq : p = .between a (g.potential b-1) := by
          simpa [directionPrev,reverseEdge,immediately] using backward.symm
        subst p
        have iBound : g.potential a < g.potential b-1 ∧ g.potential b-1 < g.potential b := by omega
        have last : g.potential b-1+1 = g.potential b := by omega
        simp [directionNext,edge,iBound,last]
  | between a i =>
    cases edge : g.next a with
    | none => simp [directionPrev,edge] at backward
    | some b =>
      by_cases interval : g.potential a < i ∧ i < g.potential b
      · by_cases first : g.potential a+1 = i
        · have eq : p = .original a := by simpa [directionPrev,edge,interval,first] using backward.symm
          subst p
          have notLast : i ≠ g.potential b := by omega
          simp [directionNext,edge,first,notLast]
        · have eq : p = .between a (i-1) := by simpa [directionPrev,edge,interval,first] using backward.symm
          subst p
          have iBound : g.potential a < i-1 ∧ i-1 < g.potential b := by omega
          have notLast : i ≠ g.potential b := by omega
          simp [directionNext,edge,iBound,notLast,show i-1+1 = i by omega]
      · simp [directionPrev,edge,interval] at backward

theorem unit_potential (g : PotentialGraph α) (p q : Vertex α)
    (edge : directionNext g p = some q) : newPotential g q = newPotential g p+1 := by
  cases p with
  | original a =>
    cases next : g.next a with
    | none => simp [directionNext,next] at edge
    | some b =>
      have selected : (if g.potential a+1 = g.potential b then Vertex.original b else
          Vertex.between a (g.potential a+1)) = q := by
        exact Option.some.inj (by simpa only [directionNext,next,Option.map_some] using edge)
      rw [← selected]
      split
      · exact ‹g.potential a+1 = g.potential b›.symm
      · rfl
  | between a i =>
    cases next : g.next a with
    | none => simp [directionNext,next] at edge
    | some b =>
      by_cases interval : g.potential a < i ∧ i < g.potential b
      · have selected : (if i+1 = g.potential b then Vertex.original b else Vertex.between a (i+1)) = q := by
          rw [directionNext,next,Option.bind_some,ite_eq_left interval] at edge
          exact Option.some.inj edge
        rw [← selected]
        split
        · exact ‹i+1 = g.potential b›.symm
        · rfl
      · simp [directionNext,next,interval] at edge

def subdivide (g : PotentialGraph α) : PotentialGraph (Vertex α) where
  next := directionNext g
  prev := directionPrev g
  potential := newPotential g
  inv := fun p q => ⟨forward_backward g p q,backward_forward g p q⟩
  increase := fun p q connected => by
    rw [unit_potential g p q connected]
    omega

theorem original_degrees (g : PotentialGraph α) (v : α) :
    (directionNext g (.original v)).isSome = (g.next v).isSome ∧
      (directionPrev g (.original v)).isSome = (g.prev v).isSome := by
  cases next : g.next v <;> cases prev : g.prev v <;> simp [directionNext,directionPrev,next,prev]

theorem intermediate_degrees (g : PotentialGraph α) (a : α) (i : Nat) :
    (directionNext g (.between a i)).isSome = (directionPrev g (.between a i)).isSome := by
  cases edge : g.next a with
  | none => simp [directionNext,directionPrev,edge]
  | some b =>
    by_cases interval : g.potential a < i ∧ i < g.potential b <;>
      simp [directionNext,directionPrev,edge,interval]

theorem endpoint_recovers (g : PotentialGraph α) (p : Vertex α)
    (endpoint : (directionNext g p).isSome ≠ (directionPrev g p).isSome) :
    ∃ v, p = .original v ∧ (g.next v).isSome ≠ (g.prev v).isSome := by
  cases p with
  | original v =>
    rw [(original_degrees g v).1,(original_degrees g v).2] at endpoint
    exact ⟨v,rfl,endpoint⟩
  | between tail clock =>
    exact (endpoint (intermediate_degrees g tail clock)).elim

end TFNP.MeteredSubdivision
