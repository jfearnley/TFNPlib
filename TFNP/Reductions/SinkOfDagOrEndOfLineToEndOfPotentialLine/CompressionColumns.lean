import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.PathCompression

/-! # Compose a family of matching steps across successive columns -/

namespace TFNP.PathCompression

structure ColumnPoint where
  row : Nat
  column : Nat
  deriving DecidableEq, Repr

def ColumnPoint.inGrid (holes length : Nat) (p : ColumnPoint) : Prop :=
  p.column ≤ length ∧ p.row < holes+(length-p.column)

def nextColumn {holes : Nat} (m : Matching holes) (length : Nat) (p : ColumnPoint) : Option ColumnPoint :=
  if p.column < length then
    (forward m (length-p.column-1) p.row).map fun row => ⟨row,p.column+1⟩
  else none

def prevColumn {holes : Nat} (m : Matching holes) (length : Nat) (p : ColumnPoint) : Option ColumnPoint :=
  if 0 < p.column ∧ p.column ≤ length then
    (backward m (length-p.column) p.row).map fun row => ⟨row,p.column-1⟩
  else none

private theorem columnMap {next : Option Nat} {p : ColumnPoint} {c : Nat} :
    next.map (fun row => ColumnPoint.mk row c) = some p ↔ next = some p.row ∧ c = p.column := by
  cases p
  cases next <;> simp [ColumnPoint.mk.injEq]

theorem nextColumn_correct {holes : Nat} (m : Matching holes) (length : Nat) (p q : ColumnPoint) :
    nextColumn m length p = some q ↔
      p.column < length ∧ q.column = p.column+1 ∧ forward m (length-p.column-1) p.row = some q.row := by
  unfold nextColumn
  by_cases within : p.column < length
  · rw [ite_eq_left within,columnMap]
    exact ⟨fun h => ⟨within,h.2.symm,h.1⟩,fun h => ⟨h.2.2,h.2.1.symm⟩⟩
  · simp [within]

theorem prevColumn_correct {holes : Nat} (m : Matching holes) (length : Nat) (p q : ColumnPoint) :
    prevColumn m length q = some p ↔ 0 < q.column ∧ q.column ≤ length ∧
      q.column = p.column+1 ∧ backward m (length-q.column) q.row = some p.row := by
  unfold prevColumn
  by_cases within : 0 < q.column ∧ q.column ≤ length
  · rw [ite_eq_left within,columnMap]
    constructor
    · rintro ⟨edge,equal⟩
      exact ⟨within.1,within.2,by omega,edge⟩
    · rintro ⟨_,_,equal,edge⟩
      exact ⟨edge,by omega⟩
  · rw [ite_eq_right within]
    constructor
    · intro h
      cases h
    · rintro ⟨positive,fits,_,_⟩
      exact (within ⟨positive,fits⟩).elim

theorem columnInverse {holes : Nat} (m : Matching holes) (length : Nat) (p q : ColumnPoint) :
    nextColumn m length p = some q ↔ prevColumn m length q = some p := by
  rw [nextColumn_correct,prevColumn_correct]
  constructor
  · rintro ⟨before,following,edge⟩
    have extra : length-q.column = length-p.column-1 := by omega
    exact ⟨by omega,by omega,following,extra.symm ▸ forward_backward m _ _ _ edge⟩
  · rintro ⟨_,before,following,edge⟩
    have extra : length-q.column = length-p.column-1 := by omega
    exact ⟨by omega,following,extra ▸ backward_forward m _ _ _ edge⟩

theorem columnBounds {holes : Nat} (m : Matching holes) (length : Nat) (p q : ColumnPoint)
    (edge : nextColumn m length p = some q) : p.inGrid holes length ∧ q.inGrid holes length := by
  obtain ⟨first,following,forwardEdge⟩ := (nextColumn_correct m length p q).mp edge
  have limits := forward_bounds m _ _ _ forwardEdge
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem blockedColumnNext {holes : Nat} (m : Matching holes) (length : Nat) (p : ColumnPoint)
    (inside : p.inGrid holes length) (before : p.column < length) (blocked : nextColumn m length p = none) :
    ∃ i : Fin (holes+1), i.val = p.row ∧ m.next i = none := by
  have row := inside.2
  have validRow : p.row < holes+(length-p.column-1)+1 := by omega
  have missing : forward m (length-p.column-1) p.row = none := by
    simpa only [nextColumn,ite_eq_left before,Option.map_eq_none_iff] using blocked
  exact unmatched_forward m _ _ validRow missing

theorem blockedColumnPrev {holes : Nat} (m : Matching holes) (length : Nat) (p : ColumnPoint)
    (inside : p.inGrid holes length) (after : 0 < p.column) (blocked : prevColumn m length p = none) :
    ∃ i : Fin holes, i.val = p.row ∧ m.prev i = none := by
  have missing : backward m (length-p.column) p.row = none := by
    simpa only [prevColumn,ite_eq_left (And.intro after inside.1),Option.map_eq_none_iff] using blocked
  exact unmatched_backward m _ _ inside.2 missing

end TFNP.PathCompression
