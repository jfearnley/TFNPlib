import TFNP.Reductions.OPDCToUniqueForwardEOPL.Frontier
import Mathlib.Data.Nat.Digits.Lemmas

/-! # The clock and initial frontiers for the scheduled OPDC search -/

namespace TFNP.OPDC.SliceWalk

def FitsSuffix (x : Instance) (remaining : Nat) (suffix : List Nat) : Prop :=
  List.Forall₂ (· ≤ ·) suffix (x.bounds.drop remaining)

theorem FitsSuffix.extend {x : Instance} {i coordinate : Nat} {suffix : List Nat}
    (axis : i < x.bounds.length) (fits : FitsSuffix x (i+1) suffix) (below : coordinate ≤ x.bounds[i]) :
    FitsSuffix x i (coordinate :: suffix) := by
  unfold FitsSuffix
  rw [List.drop_eq_getElem_cons axis]
  exact .cons below fits

theorem FitsSuffix.top (x : Instance) : FitsSuffix x x.bounds.length [] := by
  simp [FitsSuffix]

theorem readFrame_round {x : Instance} {i : Nat} {suffix s : List Nat} {log : List GridPoint}
    (read : readFrame x i suffix log = some s) : log.length < rounds x := by
  by_contra h
  simp [readFrame_eq, h] at read

theorem readFrame_fits {x : Instance} {i : Nat} {suffix s : List Nat} {log : List GridPoint}
    (valid : x.valid = true) (axis : i < x.bounds.length) (fits : FitsSuffix x (i+1) suffix)
    (read : readFrame x i suffix log = some s) : FitsSuffix x i s := by
  have len := readFrame_round read
  simp only [readFrame_eq, len, ↓reduceIte] at read
  cases traced : replay x i suffix (.search .initial) log with
  | none => simp [traced] at read
  | some a =>
    have initial : SliceProgress.Checked x i suffix (.search Bracket.initial) := Bracket.initial_checked x i suffix
    have checked := replay_checked initial traced
    cases h : nextQuery x i suffix a with
    | error e => simp [traced, h, Except.toOption] at read
    | ok t =>
      have st : t = s := by simpa [traced, h, Except.toOption] using read
      subst t
      obtain ⟨coordinate, rfl, below⟩ := by simpa only [h] using nextQuery_correct valid axis checked
      exact fits.extend axis below

theorem rounds_gt_one (x : Instance) : 1 < rounds x := by
  have ticks : ∀ (bounds : List Nat) (seed : Nat), seed ≤ bounds.foldl
      (fun w k => max w (LinearSystem.magnitudeWidth k).length) seed := by
    intro bounds
    induction bounds with
    | nil => exact fun _ => le_rfl
    | cons k rest ih => exact fun seed => (Nat.le_max_left ..).trans (ih _)
  have positive : 1 ≤ x.slotWidth := ticks _ _
  exact Nat.succ_lt_succ positive

theorem frontierPoint_initial (x : Instance) {remaining : Nat} {suffix : List Nat}
    (valid : x.valid = true) (bound : remaining ≤ x.bounds.length) (fits : FitsSuffix x remaining suffix) :
    (frontierPoint x remaining suffix (List.replicate remaining [])).isSome = true := by
  induction remaining generalizing suffix with
  | zero =>
    have grid : InGrid x suffix := by simpa [FitsSuffix, InGrid] using fits
    simp [frontierPoint, (gridCheck_iff _ _).mpr grid]
  | succ i ih =>
    have axis : i < x.bounds.length := Nat.lt_of_succ_le bound
    have nonempty : 0 < rounds x := (rounds_gt_one x).pos
    have wide : Bracket.initial.left i+1 < Bracket.initial.right x i := by
      simp [Bracket.initial, Bracket.left, Bracket.right, digit]
    have out : readFrame x i suffix [] = some ((Bracket.initial.mid x i-1) :: suffix) := by
      simp [readFrame_eq, nonempty, replay, nextQuery, nextCoordinate, wide, Except.toOption]
    have inner := readFrame_fits valid axis fits out
    simpa only [List.replicate_succ, frontierPoint, beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, out,
      Option.bind_some] using ih (Nat.le_of_succ_le bound) inner

def frontierClock (x : Instance) (f : Frontier) : Nat :=
  Nat.ofDigits (rounds x) (f.map List.length).reverse

theorem frontierClock_cons (x : Instance) (log : List GridPoint) (f : Frontier) :
    frontierClock x (log :: f) = frontierClock x f + rounds x ^ f.length * log.length := by
  simp only [frontierClock, List.map_cons, Nat.ofDigits_reverse_cons, List.length_map]

@[simp] theorem frontierClock_initial (x : Instance) (n : Nat) :
    frontierClock x (List.replicate n []) = 0 := by
  simp [frontierClock, List.map_replicate, List.reverse_replicate]

theorem frontierPoint_digits {x : Instance} {remaining : Nat} {suffix : List Nat} {f : Frontier} {p : GridPoint}
    (point : frontierPoint x remaining suffix f = some p) :
    f.length = remaining ∧ ∀ d ∈ f.map List.length, d < rounds x := by
  induction f generalizing remaining suffix with
  | nil =>
    simp only [frontierPoint] at point
    split at point
    · rename_i test
      simp [(beq_iff_eq.mp (Bool.and_eq_true_iff.mp test).1)]
    · contradiction
  | cons log inside ih =>
    cases remaining with
    | zero => contradiction
    | succ i =>
      obtain ⟨s, read, out⟩ := Option.bind_eq_some_iff.mp point
      obtain ⟨len, bounds⟩ := ih out
      exact ⟨congrArg Nat.succ len,
        fun d h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ readFrame_round read) (bounds d)⟩

theorem frontierClock_same {x : Instance} {remaining : Nat} {suffix : List Nat} {p q : GridPoint}
    {lhs rhs : Frontier} (left : frontierPoint x remaining suffix lhs = some p)
    (right : frontierPoint x remaining suffix rhs = some q) (clock : frontierClock x lhs = frontierClock x rhs) :
    lhs.map List.length = rhs.map List.length := by
  obtain ⟨lenL, boundL⟩ := frontierPoint_digits left
  obtain ⟨lenR, boundR⟩ := frontierPoint_digits right
  apply List.reverse_inj.mp
  apply Nat.injOn_ofDigits (rounds_gt_one x) remaining _ _ clock
  · simpa only [Set.mem_ofPred_eq, List.length_reverse, List.length_map, List.mem_reverse] using And.intro lenL boundL
  · simpa only [Set.mem_ofPred_eq, List.length_reverse, List.length_map, List.mem_reverse] using And.intro lenR boundR

theorem frontierClock_conflict {x : Instance} {remaining : Nat} {suffix : List Nat} {p q : GridPoint}
    {lhs rhs : Frontier} (valid : x.valid = true) (bound : remaining ≤ x.bounds.length)
    (left : frontierPoint x remaining suffix lhs = some p) (right : frontierPoint x remaining suffix rhs = some q)
    (clock : frontierClock x lhs = frontierClock x rhs) (distinct : lhs ≠ rhs) :
    IsSolution x (frontierConflict x remaining lhs rhs) :=
  frontierConflict_correct valid bound left right (frontierClock_same left right clock) distinct

end TFNP.OPDC.SliceWalk
