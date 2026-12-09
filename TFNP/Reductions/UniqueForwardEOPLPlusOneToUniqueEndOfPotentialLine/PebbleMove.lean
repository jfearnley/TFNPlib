import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.PebbleState

/-! # Reversible pebbling moves and their source answers -/

namespace TFNP.ForwardLinePebbling

open PTime.Encoding UniqueForwardEOPL PebbleSchedule

def checkedNext (x : Instance) (p : Nat) (v : Bits) : Except Answer Bits :=
  let w := x.successor.eval v
  if isVertexAt x (p + 1) w then .ok w else .error (.endOrBadStep v)

theorem checkedNext_correct {x : Instance} {p : Nat} {v : Bits} (valid : x.valid = true)
    (active : isVertexAt x p v = true) :
    match checkedNext x p v with
    | .ok w => isVertexAt x (p+1) w = true
    | .error answer => IsSolution true x answer := by
  by_cases nextAt : isVertexAt x (p+1) (x.successor.eval v) = true
  · simp [checkedNext, nextAt]
  · simp only [checkedNext, nextAt]
    obtain ⟨width, edge, rank⟩ := (isVertexAt_iff _ _ _).mp active
    have nextWidth := successor_width valid v
    have bad : x.successor.eval (x.successor.eval v) = x.successor.eval v ∨
        x.value (x.successor.eval v) ≠ p + 1 := by
      by_contra! good
      exact nextAt ((isVertexAt_iff _ _ _).mpr ⟨nextWidth, good.1.symm, good.2⟩)
    simp [IsSolution, checkWith, valid, width, edge, rank, bad]

def runAction (x : Instance) (p : List (Option Nat)) (state : Pebbles) (act : Action) : Except Answer Pebbles :=
  match checkedNext x (act.position - 1) (vertexAt x p state (act.position - 1)) with
  | .error a => .error a
  | .ok w =>
    if act.placing then .ok (state.set act.slot (some w))
    else if state[act.slot]? == some (some w) then .ok (state.set act.slot none)
    else .error (.overlappingPotentials w ((state[act.slot]?.getD none).getD []))

def move (x : Instance) (p q : List (Option Nat)) (state : Pebbles) : Except Answer Pebbles :=
  match findAction p q with
  | none => .error .invalidInstance
  | some act => runAction x p state act

private theorem checked_set {x : Instance} {p : List (Option Nat)} {state : Pebbles}
    (checked : checkPebbles x p state = true) (slot : Nat) {rank : Option Nat} {v : Option Bits}
    (new : checkSlot x (rank, v) = true) :
    checkPebbles x (p.set slot rank) (state.set slot v) = true := by
  apply (checkPebbles_iff _ _ _).mpr
  have old := (checkPebbles_iff _ _ _).mp checked
  apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_set] using old.length_eq)
  intro i pi vi
  change checkSlot x ((p.set slot rank)[i], (state.set slot v)[i]) = true
  by_cases same : slot = i
  · subst i
    simpa only [List.getElem_set_self] using new
  · rw [List.getElem_set_ne same, List.getElem_set_ne same]
    exact old.get (List.length_set ▸ pi) (List.length_set ▸ vi)

private theorem slot_empty {x : Instance} {p : List (Option Nat)} {state : Pebbles} {i : Nat}
    (checked : checkPebbles x p state = true) (empty : p[i]? = some none) : state[i]? = some none := by
  have old := (checkPebbles_iff _ _ _).mp checked
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp empty
  have stateFits : i < state.length := old.length_eq ▸ inside
  have pair := old.get inside stateFits
  change checkSlot x (p[i], state[i]) = true at pair
  rw [eq] at pair
  cases read : state[i] with
  | none => simp [List.getElem?_eq_getElem stateFits, read]
  | some v => simp [read, checkSlot] at pair

private theorem slot_occupied {x : Instance} {p : List (Option Nat)} {state : Pebbles} {i rank : Nat}
    (checked : checkPebbles x p state = true) (occupied : p[i]? = some (some rank)) :
    ∃ v, state[i]? = some (some v) ∧ isVertexAt x rank v = true := by
  have old := (checkPebbles_iff _ _ _).mp checked
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp occupied
  have stateFits : i < state.length := old.length_eq ▸ inside
  have pair := old.get inside stateFits
  change checkSlot x (p[i], state[i]) = true at pair
  rw [eq] at pair
  cases read : state[i] with
  | none => simp [read, checkSlot] at pair
  | some v => exact ⟨v, by simp [List.getElem?_eq_getElem stateFits, read], by simpa [read, checkSlot] using pair⟩

private theorem vertexAt_after_action {x : Instance} {p q : List (Option Nat)} {state : Pebbles}
    {rank slot : Nat} {w : Option Bits} (change : Change p q (rank+1))
    (support : rank = 0 ∨ some rank ∈ p) (notSupport : p[slot]? ≠ some (some rank)) :
    vertexAt x q (state.set slot w) rank = vertexAt x p state rank := by
  by_cases zero : rank = 0
  · simp [vertexAt, zero]
  have read : p[p.idxOf (some rank)]? = some (some rank) := by
    have inside := List.idxOf_lt_length_iff.mpr (support.resolve_left zero)
    rw [List.getElem?_eq_getElem inside, List.getElem_idxOf]
  have off : slot ≠ p.idxOf (some rank) := by
    intro same
    exact notSupport (same ▸ read)
  simp [vertexAt, zero, ← change.idxOf_other (by omega : rank + 1 ≠ rank), List.getElem?_set_ne off]

private theorem set_restore {state : Pebbles} {i : Nat} {old new : Option Bits}
    (read : state[i]? = some old) : (state.set i new).set i old = state := by
  obtain ⟨fits, eq⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.set_set, ← eq, List.set_getElem_self fits]

/-- Executing a legal move either yields a certified source answer, or yields a checked
state that is taken back to the original state by the reverse move. -/
theorem move_correct {x : Instance} {p q : List (Option Nat)} {state : Pebbles}
    (valid : x.valid = true) (legal : LegalMove 0 p q) (checked : checkPebbles x p state = true) :
    match move x p q state with
    | .error a => IsSolution true x a
    | .ok next => checkPebbles x q next = true ∧ move x q p next = .ok state := by
  obtain ⟨rank, change, support⟩ := legal
  have support := support.imp id And.left
  have active := vertexAt_support valid checked support
  obtain ⟨act, action, position, slotFits, oldSlot, newPositions⟩ := change.findAction_spec
  have reverse := change.findAction_reverse
  rw [action, Option.map_some] at reverse
  have rankEq : act.position - 1 = rank := by omega
  have notSupport : p[act.slot]? ≠ some (some rank) := by
    intro eq
    rw [oldSlot] at eq
    cases act.placing <;> simp_all
  have stepCorrect := checkedNext_correct valid active
  simp only [move, action, reverse, runAction, rankEq]
  cases step : checkedNext x rank (vertexAt x p state rank) with
  | error a => simpa only [step] using (show IsSolution true x a by simpa only [step] using stepCorrect)
  | ok w =>
    have nextAt : isVertexAt x (rank+1) w = true := by simpa only [step] using stepCorrect
    cases place : act.placing with
    | true =>
      have empty : state[act.slot]? = some none := slot_empty checked (by simpa only [place, ↓reduceIte] using oldSlot)
      have new : q = p.set act.slot (some (rank+1)) := by simpa only [place, ↓reduceIte] using newPositions
      have sameSupport := vertexAt_after_action (x := x) (state := state) (w := some w) change support notSupport
      simp only [↓reduceIte, sameSupport, step, Bool.not_true, Bool.false_eq_true]
      refine ⟨?_, ?_⟩
      · rw [new]
        exact checked_set checked _ nextAt
      · have oldLength := ((checkPebbles_iff _ _ _).mp checked).length_eq
        have fits : act.slot < state.length := oldLength ▸ slotFits
        simp only [List.getElem?_set, fits, ↓reduceIte, beq_self_eq_true]
        exact congrArg Except.ok (set_restore empty)
    | false =>
      have used : p[act.slot]? = some (some (rank+1)) := by
        simpa only [place, Bool.false_eq_true, ↓reduceIte] using oldSlot
      obtain ⟨u, read, atU⟩ := slot_occupied checked used
      by_cases same : w = u
      · subst u
        have new : q = p.set act.slot none := by
          simpa only [place, Bool.false_eq_true, ↓reduceIte] using newPositions
        have sameSupport := vertexAt_after_action (x := x) (state := state) (w := none) change support notSupport
        simp only [Bool.false_eq_true, ↓reduceIte, read, beq_self_eq_true, sameSupport, step, Bool.not_false]
        constructor
        · rw [new]
          exact checked_set checked _ rfl
        · exact congrArg Except.ok (set_restore read)
      · simp only [Bool.false_eq_true, ↓reduceIte, read, beq_iff_eq, Option.some.injEq, Ne.symm same,
          Option.getD_some]
        exact collision valid nextAt atU same

end TFNP.ForwardLinePebbling
