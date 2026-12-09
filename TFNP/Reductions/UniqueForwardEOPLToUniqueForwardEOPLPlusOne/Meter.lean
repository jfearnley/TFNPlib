import TFNP.Problems.UniqueForwardEOPL

/-!
# Unit-increment subdivision of a forward potential line

Represent a subdivided vertex by an original active vertex and a time in
its outgoing potential interval. When the edge is non-increasing, keep
its initial time so it gives a checkable bad step. Coincident subdivision
times project to equal or interleaving original potentials.

## References

Fearnley, Gordon, Mehta and Savani, Lemma 18 of
[Unique End of Potential Line](https://arxiv.org/pdf/1811.03841v1#page=24).
-/

namespace TFNP.UniqueForwardEOPL

open PTime.Encoding

structure MeteredPosition where
  vertex : Bits
  time : Nat
  deriving Repr, DecidableEq, BinaryEncoding

def MeteredPosition.check (x : Instance) (p : MeteredPosition) : Bool :=
  let successor := x.successor.eval p.vertex
  let start := x.value p.vertex
  p.vertex.length == x.successor.inputWidth && p.vertex != successor && start ≤ p.time &&
    (p.time == start || p.time < x.value successor)

theorem MeteredPosition.check_iff (x : Instance) (p : MeteredPosition) :
    p.check x = true ↔ p.vertex.length = x.successor.inputWidth ∧
      p.vertex ≠ x.successor.eval p.vertex ∧ x.value p.vertex ≤ p.time ∧
      (p.time = x.value p.vertex ∨ p.time < x.value (x.successor.eval p.vertex)) := by
  simp [MeteredPosition.check, Bool.and_eq_true, and_assoc]

def advance (input : Instance × MeteredPosition) : Option MeteredPosition :=
  let (x, p) := input
  let s := x.successor.eval p.vertex
  let time := p.time + 1
  if time < x.value s then some ⟨p.vertex, time⟩
  else if time == x.value s && s != x.successor.eval s then some ⟨s, time⟩
  else none

theorem successor_width {x : Instance} (valid : x.valid = true) (v : Bits) :
    (x.successor.eval v).length = x.successor.inputWidth := by
  simp only [Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at valid
  exact (x.successor.eval_length v).trans valid.1.1.1.1.2.symm

theorem advance_correct {x : Instance} (valid : x.valid = true) {p q : MeteredPosition}
    (active : p.check x = true) (step : advance (x, p) = some q) :
    q.check x = true ∧ q.time = p.time + 1 := by
  obtain ⟨width, edge, lower, _⟩ := (p.check_iff x).mp active
  unfold advance at step
  dsimp only at step
  split at step
  · rename_i upper
    cases step
    exact ⟨(MeteredPosition.check_iff _ _).mpr ⟨width, edge, lower.trans (Nat.le_succ _), Or.inr upper⟩, rfl⟩
  · split at step
    · rename_i endpoint
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at endpoint
      cases step
      exact ⟨(MeteredPosition.check_iff _ _).mpr
        ⟨successor_width valid _, endpoint.2, endpoint.1.ge, Or.inl endpoint.1⟩, rfl⟩
    · contradiction

theorem advance_clock_le {x : Instance} {p q : MeteredPosition}
    (step : advance (x, p) = some q) : q.time ≤ x.value (x.successor.eval p.vertex) := by
  simp only [advance] at step
  split at step
  · rename_i before
    cases step
    exact Nat.le_of_lt before
  · split at step
    · rename_i atEnd
      cases step
      exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp atEnd).1).le
    · contradiction

theorem advance_terminal {x : Instance} (valid : x.valid = true) {p : MeteredPosition}
    (active : p.check x = true) (terminal : advance (x, p) = none) :
    IsSolution false x (.endOrBadStep p.vertex) := by
  obtain ⟨width, edge, _, origin⟩ := (p.check_iff x).mp active
  let y := x.successor.eval p.vertex
  have noMore : ¬p.time + 1 < x.value y := by
    intro lt
    simp [advance, y, lt] at terminal
  simp only [IsSolution, checkWith, valid, Bool.true_and, bne_iff_ne, Bool.and_eq_true,
    beq_iff_eq, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  refine ⟨⟨width, edge⟩, ?_⟩
  change x.successor.eval y = y ∨ x.value y ≤ x.value p.vertex
  by_cases eq : p.time + 1 = x.value y
  · left
    by_contra moving
    have reversed : y ≠ x.successor.eval y := fun same => moving same.symm
    have stopped : y = x.successor.eval y := by simpa [advance, y, eq] using terminal
    exact reversed stopped
  · right
    change p.time = x.value p.vertex ∨ p.time < x.value y at origin
    omega

private theorem overlap_end {x : Instance} {p : MeteredPosition}
    (active : p.check x = true) (inside : x.value p.vertex < p.time) :
    p.time < x.value (x.successor.eval p.vertex) := by
  obtain starts | later := ((p.check_iff x).mp active).2.2.2
  · omega
  · exact later

def recoverOverlap (input : Instance × MeteredPosition × MeteredPosition) : Answer :=
  let (x, p, q) := input
  if x.value p.vertex ≤ x.value q.vertex then .overlappingPotentials p.vertex q.vertex
  else .overlappingPotentials q.vertex p.vertex

theorem recoverOverlap_correct {x : Instance} (valid : x.valid = true) {p q : MeteredPosition}
    (hp : p.check x = true) (hq : q.check x = true) (different : p ≠ q) (sameTime : p.time = q.time) :
    IsSolution false x (recoverOverlap (x, p, q)) := by
  have verts : p.vertex ≠ q.vertex := by
    intro eq
    apply different
    cases p; cases q; congr
  have overlap {u v : MeteredPosition} (hu : u.check x = true) (hv : v.check x = true) (ne : u.vertex ≠ v.vertex)
      (clock : u.time = v.time) (order : x.value u.vertex ≤ x.value v.vertex) :
      IsSolution false x (.overlappingPotentials u.vertex v.vertex) := by
    obtain ⟨wu, eu, _, _⟩ := (u.check_iff x).mp hu
    obtain ⟨wv, ev, lower, _⟩ := (v.check_iff x).mp hv
    have period : x.value u.vertex = x.value v.vertex ∨
        (x.value u.vertex < x.value v.vertex ∧ x.value v.vertex < x.value (x.successor.eval u.vertex)) := by
      by_cases eq : x.value u.vertex = x.value v.vertex
      · exact Or.inl eq
      · have before : x.value u.vertex < u.time := by omega
        have endTime := overlap_end hu before
        exact Or.inr ⟨by omega, by omega⟩
    simpa only [IsSolution, checkWith, valid, Bool.true_and, Bool.false_eq_true, Bool.not_false,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
      using ⟨⟨⟨⟨⟨wu, wv⟩, ne⟩, eu⟩, ev⟩, period⟩
  unfold recoverOverlap
  dsimp only
  split
  · exact overlap hp hq verts sameTime ‹_›
  · exact overlap hq hp verts.symm sameTime.symm (Nat.le_of_lt (Nat.lt_of_not_ge ‹_›))

end TFNP.UniqueForwardEOPL
