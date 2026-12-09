import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

/-!
# Random access to the reversible pebbling schedule

A time identifies a single configuration of pebble positions. At one level of
recursion the schedule reaches the midpoint, places a pebble there, reclaims the
earlier pebbles in reverse order, and then continues from the midpoint. Computing
a configuration follows one branch per depth and does not enumerate the moves.

## References

Fearnley, Gordon, Mehta and Savani, Appendix B.3 of
[Unique End of Potential Line](https://arxiv.org/abs/1811.03841).
-/

namespace TFNP.PebbleSchedule

def steps : Nat → Nat
  | 0 => 0
  | depth + 1 => 3 * steps depth + 1

def reach : Nat → Nat
  | 0 => 0
  | depth + 1 => 2 * reach depth + 1

def positions : Nat → Nat → Nat → List (Option Nat)
  | 0, _, _ => []
  | depth + 1, base, time =>
      let first := steps depth
      let midpoint := base + reach depth + 1
      if time ≤ first then none :: positions depth base time
      else if time ≤ 2 * first + 1 then
        some midpoint :: positions depth base (2 * first + 1 - time)
      else some midpoint :: positions depth midpoint (time - (2 * first + 1))

/-- The schedule bounds at every level, prepared in one pass over the pebble slots. -/
def scheduleInfo (slots : List Unit) : Nat × Nat × List (Nat × Nat) :=
  slots.foldl (fun (moves, span, rows) _ => (3 * moves + 1, 2 * span + 1, (moves, span) :: rows))
    (0, 0, [])

def positionsFromRows : List (Nat × Nat) → Nat → Nat → List (Option Nat)
  | [], _, _ => []
  | (first, span) :: rows, base, time =>
    let midpoint := base + span + 1
    let (pebble, nextBase, nextTime) :=
      if time ≤ first then (none, base, time)
      else if time ≤ 2 * first + 1 then (some midpoint, base, 2 * first + 1 - time)
      else (some midpoint, midpoint, time - (2 * first + 1))
    pebble :: positionsFromRows rows nextBase nextTime

private theorem scheduleInfo_cons (slot : Unit) (slots : List Unit) {moves span : Nat} {rows : List (Nat × Nat)}
    (info : scheduleInfo slots = (moves, span, rows)) :
    scheduleInfo (slot :: slots) = (3 * moves + 1, 2 * span + 1, (moves, span) :: rows) := by
  have rotate : slot :: slots = slots ++ [slot] := by
    exact List.ext_getElem (by simp) (fun _ _ _ => Subsingleton.elim _ _)
  unfold scheduleInfo at info ⊢
  rw [rotate, List.foldl_append, info]
  rfl

theorem scheduleInfo_sizes (slots : List Unit) :
    (scheduleInfo slots).1 = steps slots.length ∧ (scheduleInfo slots).2.1 = reach slots.length := by
  induction slots with
  | nil => exact ⟨rfl, rfl⟩
  | cons slot slots ih =>
    rcases info : scheduleInfo slots with ⟨moves, span, rows⟩
    rw [info] at ih
    have next := scheduleInfo_cons slot slots info
    obtain ⟨moveEq, spanEq⟩ := ih
    change moves = steps slots.length at moveEq
    change span = reach slots.length at spanEq
    simp only [next, List.length_cons, steps, reach, moveEq, spanEq, and_self]

theorem positionsFromRows_eq (slots : List Unit) (base time : Nat) :
    positionsFromRows (scheduleInfo slots).2.2 base time = positions slots.length base time := by
  induction slots generalizing base time with
  | nil => rfl
  | cons slot slots ih =>
    rcases info : scheduleInfo slots with ⟨moves, span, rows⟩
    have sizes := scheduleInfo_sizes slots
    rw [info] at sizes ih
    have next := scheduleInfo_cons slot slots info
    simp only [next, List.length_cons, positions, positionsFromRows, ← sizes.1, ← sizes.2]
    split <;> (try split) <;> simp only [ih]

@[simp] theorem positions_length (depth base time : Nat) : (positions depth base time).length = depth := by
  induction depth generalizing base time with
  | zero => rfl
  | succ depth ih => simp only [positions]; split <;> (try split) <;> simp [ih]

@[simp] theorem positions_zero (depth base : Nat) : positions depth base 0 = List.replicate depth none := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [positions, ih, List.replicate_succ]

theorem reach_succ_eq_pow (depth : Nat) : reach depth + 1 = 2 ^ depth := by
  induction depth with
  | zero => rfl
  | succ depth ih => rw [reach, Nat.pow_succ, ← ih]; omega

private theorem steps_positive {depth : Nat} (h : depth ≠ 0) : 0 < steps depth := by
  cases depth with
  | zero => contradiction
  | succ depth => simp [steps]

theorem occupied_in_range {depth base time p : Nat} (occupied : some p ∈ positions depth base time) :
    base < p ∧ p ≤ base + reach depth := by
  induction depth generalizing base time with
  | zero => simp [positions] at occupied
  | succ depth ih =>
    simp only [positions] at occupied
    split at occupied
    · have inner : some p ∈ positions depth base time := by simpa using occupied
      obtain ⟨lo, hi⟩ := ih inner
      simp only [reach]
      omega
    · split at occupied
      · have which := List.mem_cons.mp occupied
        rcases which with equal | inner
        · have eq := Option.some.inj equal
          simp only [reach]
          omega
        · obtain ⟨lo, hi⟩ := ih inner
          simp only [reach]
          omega
      · have which := List.mem_cons.mp occupied
        rcases which with equal | inner
        · have eq := Option.some.inj equal
          simp only [reach]
          omega
        · obtain ⟨lo, hi⟩ := ih inner
          simp only [reach]
          omega

theorem occupied_nodup (depth base time : Nat) : ((positions depth base time).filterMap id).Nodup := by
  induction depth generalizing base time with
  | zero => simp [positions]
  | succ depth ih =>
    simp only [positions]
    split
    · simpa using ih base time
    · split
      · simp only [List.filterMap_cons, id_eq, List.nodup_cons]
        refine ⟨?_, ih base _⟩
        intro present
        have occupied := List.mem_filterMap.mp present
        obtain ⟨_, existsPebble, eq⟩ := occupied
        change _ = some (base + reach depth + 1) at eq
        rw [eq] at existsPebble
        have bound := (occupied_in_range existsPebble).2
        omega
      · simp only [List.filterMap_cons, id_eq, List.nodup_cons]
        refine ⟨?_, ih _ _⟩
        intro present
        obtain ⟨_, existsPebble, eq⟩ := List.mem_filterMap.mp present
        change _ = some (base + reach depth + 1) at eq
        rw [eq] at existsPebble
        exact (Nat.lt_irrefl _) (occupied_in_range existsPebble).1

theorem reached_at_end {depth : Nat} (positive : depth ≠ 0) (base : Nat) :
    some (base + reach depth) ∈ positions depth base (steps depth) := by
  induction depth generalizing base with
  | zero => contradiction
  | succ depth ih =>
    have after : ¬3 * steps depth + 1 ≤ steps depth := by omega
    simp only [positions, steps, after, ↓reduceIte, reach]
    by_cases zero : depth = 0
    · subst depth
      simp [steps, reach]
    · have positive := steps_positive zero
      have last : ¬3 * steps depth + 1 ≤ 2 * steps depth + 1 := by omega
      have inner : 3 * steps depth + 1 - (2 * steps depth + 1) = steps depth := by omega
      have vertex : base + (2 * reach depth + 1) = base + reach depth + 1 + reach depth := by omega
      simp only [last, ↓reduceIte, inner, vertex]
      exact List.mem_cons_of_mem _ (ih zero (base + reach depth + 1))

/-- A single pebble changes between unused and the indicated position. -/
inductive Change : List (Option Nat) → List (Option Nat) → Nat → Prop
  | place (tail : List (Option Nat)) (p : Nat) : Change (none :: tail) (some p :: tail) p
  | remove (tail : List (Option Nat)) (p : Nat) : Change (some p :: tail) (none :: tail) p
  | under (above : Option Nat) {a b : List (Option Nat)} {p : Nat} :
      Change a b p → Change (above :: a) (above :: b) p

theorem Change.reverse {a b : List (Option Nat)} {p : Nat} (move : Change a b p) : Change b a p := by
  induction move with
  | place tail p => exact .remove tail p
  | remove tail p => exact .place tail p
  | under above _ ih => exact .under above ih

structure Action where
  slot : Nat
  position : Nat
  placing : Bool
  deriving DecidableEq, Repr

def findAction : List (Option Nat) → List (Option Nat) → Option Action
  | none :: _, some p :: _ => some ⟨0, p, true⟩
  | some p :: _, none :: _ => some ⟨0, p, false⟩
  | _ :: old, _ :: new => (findAction old new).map fun a => { a with slot := a.slot + 1 }
  | _, _ => none

theorem Change.findAction_spec {a b : List (Option Nat)} {p : Nat} (move : Change a b p) :
    ∃ act, findAction a b = some act ∧ act.position = p ∧ act.slot < a.length ∧
      a[act.slot]? = some (if act.placing then none else some p) ∧
      b = a.set act.slot (if act.placing then some p else none) := by
  induction move with
  | place tail p => exact ⟨⟨0, p, true⟩, rfl, rfl, Nat.zero_lt_succ _, rfl, rfl⟩
  | remove tail p => exact ⟨⟨0, p, false⟩, rfl, rfl, Nat.zero_lt_succ _, rfl, rfl⟩
  | @under head a b p move ih =>
    obtain ⟨act, found, position, fits, old, new⟩ := ih
    refine ⟨{ act with slot := act.slot + 1 }, ?_, position, ?_, ?_, ?_⟩
    · cases head <;> simp [findAction, found]
    · simpa using Nat.succ_lt_succ fits
    · exact old
    · exact congrArg (head :: ·) new

theorem Change.findAction_reverse {a b : List (Option Nat)} {p : Nat} (move : Change a b p) :
    findAction b a = (findAction a b).map fun act => { act with placing := !act.placing } := by
  induction move with
  | place tail p => rfl
  | remove tail p => rfl
  | under head move ih =>
    cases head <;> simp [findAction, ih, Option.map_map, Function.comp_def]

theorem Change.idxOf_other {a b : List (Option Nat)} {p q : Nat} (move : Change a b p) (ne : p ≠ q) :
    a.idxOf (some q) = b.idxOf (some q) := by
  induction move with
  | place tail p => simp [ne]
  | remove tail p => simp [ne]
  | under head move ih => simp [List.idxOf_cons, ih ne]

/-- The permanent pebble at `base`, or a pebble shared by both configurations,
permits placement or removal of its successor. -/
def LegalMove (base : Nat) (before after : List (Option Nat)) : Prop :=
  ∃ predecessor, Change before after (predecessor + 1) ∧
    (predecessor = base ∨ some predecessor ∈ before ∧ some predecessor ∈ after)

theorem LegalMove.reverse {base : Nat} {a b : List (Option Nat)} (move : LegalMove base a b) : LegalMove base b a := by
  obtain ⟨p, change, permanent | ⟨inA, inB⟩⟩ := move
  · exact ⟨p, change.reverse, Or.inl permanent⟩
  · exact ⟨p, change.reverse, Or.inr ⟨inB, inA⟩⟩

theorem LegalMove.under {base : Nat} {a b : List (Option Nat)} (move : LegalMove base a b) (above : Option Nat) :
    LegalMove base (above :: a) (above :: b) := by
  obtain ⟨p, change, permanent | ⟨inA, inB⟩⟩ := move
  · exact ⟨p, .under _ change, Or.inl permanent⟩
  · exact ⟨p, .under _ change, Or.inr ⟨List.mem_cons_of_mem _ inA, List.mem_cons_of_mem _ inB⟩⟩

theorem LegalMove.withAnchor {base midpoint : Nat} {a b : List (Option Nat)} (move : LegalMove midpoint a b) :
    LegalMove base (some midpoint :: a) (some midpoint :: b) := by
  obtain ⟨p, change, permanent | ⟨inA, inB⟩⟩ := move
  · subst p
    exact ⟨midpoint, .under _ change, Or.inr ⟨by simp, by simp⟩⟩
  · exact ⟨p, .under _ change, Or.inr ⟨List.mem_cons_of_mem _ inA, List.mem_cons_of_mem _ inB⟩⟩

/-- Consecutive times give legal reversible moves throughout the schedule. -/
theorem positions_step {depth time : Nat} (more : time < steps depth) (base : Nat) :
    LegalMove base (positions depth base time) (positions depth base (time + 1)) := by
  induction depth generalizing base time with
  | zero => simp [steps] at more
  | succ depth ih =>
    let first := steps depth
    let midpoint := base + reach depth + 1
    change time < 3 * first + 1 at more
    change LegalMove base
      (if time ≤ first then none :: positions depth base time
        else if time ≤ 2 * first + 1 then some midpoint :: positions depth base (2 * first + 1 - time)
        else some midpoint :: positions depth midpoint (time - (2 * first + 1)))
      (if time + 1 ≤ first then none :: positions depth base (time+1)
        else if time+1 ≤ 2 * first + 1 then some midpoint :: positions depth base (2 * first + 1 - (time+1))
        else some midpoint :: positions depth midpoint (time+1 - (2 * first + 1)))
    rcases Nat.lt_trichotomy time first with before | rfl | after
    · have next : time + 1 ≤ first := by omega
      simp only [Nat.le_of_lt before, next, ↓reduceIte]
      exact (ih before base).under none
    · have after : ¬first + 1 ≤ first := by omega
      have remains : first + 1 ≤ 2 * first + 1 := by omega
      have revert : 2 * first + 1 - (first + 1) = first := by omega
      simp only [Nat.le_refl, after, remains, revert, ↓reduceIte]
      refine ⟨base + reach depth, .place _ _, ?_⟩
      by_cases zero : depth = 0
      · exact Or.inl (by simp [zero, reach])
      · have found := reached_at_end zero base
        exact Or.inr ⟨List.mem_cons_of_mem _ found, List.mem_cons_of_mem _ found⟩
    · have pastFirst : ¬time ≤ first := by omega
      have nextPastFirst : ¬time+1 ≤ first := by omega
      simp only [pastFirst, nextPastFirst, ↓reduceIte]
      rcases Nat.lt_trichotomy time (2 * first + 1) with rewind | atMid | lastPart
      · have next : time + 1 ≤ 2 * first + 1 := by omega
        have short : 2 * first + 1 - (time+1) < first := by omega
        have plus : (2 * first + 1 - (time+1)) + 1 = 2 * first + 1 - time := by omega
        simp only [Nat.le_of_lt rewind, next, ↓reduceIte]
        have inverse := ih short base
        rw [plus] at inverse
        exact inverse.reverse.under (some midpoint)
      · have next : ¬time + 1 ≤ 2 * first + 1 := by omega
        have once : time + 1 - (2 * first + 1) = 1 := by omega
        have zero : 2 * first + 1 - time = 0 := by omega
        have short : 0 < first := by omega
        simp only [Nat.le_of_eq atMid, next, ↓reduceIte, zero, once]
        have move : LegalMove midpoint (positions depth midpoint 0) (positions depth midpoint 1) := ih short midpoint
        have same : positions depth midpoint 0 = positions depth base 0 := by simp
        rw [same] at move
        exact move.withAnchor
      · have no : ¬time ≤ 2 * first + 1 := by omega
        have next : ¬time + 1 ≤ 2 * first + 1 := by omega
        have short : time - (2 * first + 1) < first := by omega
        have plus : (time - (2 * first + 1)) + 1 = time + 1 - (2 * first + 1) := by omega
        simp only [no, next, ↓reduceIte]
        have move := ih short midpoint
        rw [plus] at move
        exact move.withAnchor

end TFNP.PebbleSchedule
