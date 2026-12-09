import TFNP.Reductions.OPDCToUniqueForwardEOPL.SliceQuery

/-!
# Frontiers of the fixed-round OPDC search

A frontier stores the histories of the slices on the path to the next
zero-dimensional query. The history lengths give its location in the
fixed-round search tree. A conflict at one location is detected at the
first slice along the path whose two histories disagree.
-/

namespace TFNP.OPDC.SliceWalk

abbrev Frontier := List (List GridPoint)

def rounds (x : Instance) : Nat := x.slotWidth + 1

/-- Zero marks a rejected history. A successful result stores one plus the coordinate. -/
def readCoordinateCode (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) : Nat :=
  if log.length < rounds x then
    replayAs x i suffix 0 (fun state =>
      match nextCoordinate x i state with
      | none => 0
      | some coordinate => coordinate % (coord x.bounds i + 1) + 1) (.search .initial) log
  else 0

open PTime.SourceMeasurement (natBits maximumOf)

private theorem coord_bits_le (coordinates : List Nat) (i : Nat) :
    natBits (coord coordinates i) ≤ maximumOf natBits coordinates := by
  induction coordinates generalizing i with
  | nil =>
    change natBits (coord [] i) ≤ 0
    apply PTime.Number.BinaryNat.length_le_of_value_lt
    simp [coord, PTime.Number.BinaryNat.toNat_ofNat]
  | cons first rest ih =>
    cases i with
    | zero => exact le_max_left ..
    | succ i => exact (ih i).trans (le_max_right ..)

theorem readCoordinateCode_bits (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) :
    natBits (readCoordinateCode x i suffix log) ≤ maximumOf natBits x.bounds + 1 := by
  have bounded : readCoordinateCode x i suffix log ≤ coord x.bounds i + 1 := by
    unfold readCoordinateCode
    rw [replayAs_eq]
    split
    · cases replay x i suffix (.search .initial) log with
      | none => exact Nat.zero_le _
      | some state =>
        change (match nextCoordinate x i state with
          | none => 0
          | some next => next % (coord x.bounds i + 1) + 1) ≤ coord x.bounds i + 1
        cases nextCoordinate x i state with
        | none => exact Nat.zero_le _
        | some next => exact Nat.succ_le_of_lt (Nat.mod_lt next (Nat.succ_pos _))
    · exact Nat.zero_le _
  have before := PTime.Number.BinaryNat.value_lt_pow_length (PTime.Number.BinaryNat.ofNat (coord x.bounds i))
  have coordSmall : coord x.bounds i < 2 ^ maximumOf natBits x.bounds := by
    exact (by simpa only [PTime.Number.BinaryNat.toNat_ofNat, natBits] using before : coord x.bounds i < 2 ^ natBits (coord x.bounds i)).trans_le
      (Nat.pow_le_pow_right (by decide) (coord_bits_le x.bounds i))
  apply PTime.Number.BinaryNat.length_le_of_value_lt
  rw [PTime.Number.BinaryNat.toNat_ofNat, Nat.pow_succ]
  have pos : 0 < 2 ^ maximumOf natBits x.bounds := Nat.two_pow_pos _
  omega

ptime_source_postcondition readCoordinateCode using readCoordinateCode_bits

def readCoordinate (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) : Option Nat :=
  let code := readCoordinateCode x i suffix log
  if code == 0 then none else some (code - 1)

private theorem readCoordinate_eq (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) :
    readCoordinate x i suffix log =
      if log.length < rounds x then
        match replay x i suffix (.search .initial) log with
        | some state => (nextCoordinate x i state).map fun k => k % (coord x.bounds i + 1)
        | none => none
      else none := by
  unfold readCoordinate readCoordinateCode
  rw [replayAs_eq]
  split
  · cases replay x i suffix (.search .initial) log with
    | none => rfl
    | some state => cases next : nextCoordinate x i state <;> simp [next]
  · rfl

def readFrame (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) : Option (List Nat) :=
  (readCoordinate x i suffix log).map (· :: suffix)

private theorem coord_le_bound {x : Instance} {p : GridPoint} (fits : InGrid x p) (i : Nat) :
    coord p i ≤ coord x.bounds i := by
  by_cases inside : i < p.length
  · have bound : i < x.bounds.length := fits.length_eq ▸ inside
    have limit := fits.get inside bound
    change p[i] ≤ x.bounds[i] at limit
    simpa only [coord, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem bound, Option.getD_some] using limit
  · simp [coord, List.getElem?_eq_none (Nat.le_of_not_lt inside)]

private theorem coordinate_bounded {x : Instance} {i : Nat} {suffix : List Nat} {state : SliceProgress} {k : Nat}
    (checked : state.Checked x i suffix) (selected : nextCoordinate x i state = some k) : k ≤ coord x.bounds i := by
  cases state with
  | solved p =>
    have same : coord p i = k := Option.some.inj selected
    exact same ▸ coord_le_bound checked.1.1 i
  | search b =>
    by_cases wide : b.left i + 1 < b.right x i
    · have chosen : b.mid x i - 1 = k := by simpa [nextCoordinate, wide] using selected
      have bracket : b.right x i ≤ coord x.bounds i + 2 := by
        cases top : b.upper with
        | none => simp [Bracket.right, top, coord]
        | some p =>
          have fits := coord_le_bound (checked.2.2 p top).1.1 i
          simp only [Bracket.right, top]
          omega
      unfold Bracket.mid at chosen
      omega
    · simp [nextCoordinate, wide] at selected

theorem readFrame_eq (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) :
    readFrame x i suffix log =
    if log.length < rounds x then
      match replay x i suffix (.search .initial) log with
      | some state => (nextQuery x i suffix state).toOption
      | none => none
    else none := by
  simp only [readFrame, readCoordinate_eq]
  split
  · cases traced : replay x i suffix (.search .initial) log with
    | none => rfl
    | some state =>
      change ((nextCoordinate x i state).map (fun coordinate => coordinate % (coord x.bounds i + 1))).map
        (· :: suffix) = (nextQuery x i suffix state).toOption
      rw [nextQuery_toOption]
      cases selected : nextCoordinate x i state with
      | none => rfl
      | some k =>
        have initial : SliceProgress.Checked x i suffix (.search Bracket.initial) := Bracket.initial_checked x i suffix
        have fits := coordinate_bounded (replay_checked initial traced) selected
        simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le fits)]
  · rfl

def frontierPoint (x : Instance) (remaining : Nat) (suffix : List Nat) : Frontier → Option GridPoint
  | [] => if remaining == 0 && gridCheck x suffix then some suffix else none
  | log :: inside =>
    if remaining == 0 then none else
      (readFrame x (remaining-1) suffix log).bind fun s => frontierPoint x (remaining-1) s inside

theorem frontierPoint_inGrid {x : Instance} {remaining : Nat} {suffix : List Nat}
    {f : Frontier} {p : GridPoint} (point : frontierPoint x remaining suffix f = some p) : InGrid x p := by
  induction f generalizing remaining suffix with
  | nil =>
    simp only [frontierPoint] at point
    split at point
    · rename_i test
      exact Option.some.inj point ▸ (gridCheck_iff _ _).mp (Bool.and_eq_true_iff.mp test).2
    · contradiction
  | cons log inside ih =>
    cases remaining with
    | zero => contradiction
    | succ i =>
      obtain ⟨s, _, out⟩ := Option.bind_eq_some_iff.mp point
      exact ih out

def frontierConflict (x : Instance) (remaining : Nat) : Frontier → Frontier → Answer
  | log :: inside, other :: rest =>
    if log == other then frontierConflict x (remaining-1) inside rest else traceConflict x (remaining-1) log other
  | _, _ => .invalidInstance

theorem frontierConflict_correct {x : Instance} {remaining : Nat} {suffix : List Nat} {p q : GridPoint}
    {lhs rhs : Frontier} (valid : x.valid = true) (bound : remaining ≤ x.bounds.length)
    (left : frontierPoint x remaining suffix lhs = some p) (right : frontierPoint x remaining suffix rhs = some q)
    (location : lhs.map List.length = rhs.map List.length) (distinct : lhs ≠ rhs) :
    IsSolution x (frontierConflict x remaining lhs rhs) := by
  induction lhs generalizing remaining suffix rhs with
  | nil =>
    have empty : rhs = [] := List.map_eq_nil_iff.mp location.symm
    exact (distinct empty.symm).elim
  | cons log inside ih =>
    cases rhs with
    | nil => simp at location
    | cons other rest =>
      obtain ⟨lengthEq, innerEq⟩ := List.cons.inj location
      cases remaining with
      | zero => contradiction
      | succ i =>
        obtain ⟨s, fromLeft, endLeft⟩ := Option.bind_eq_some_iff.mp left
        obtain ⟨t, fromRight, endRight⟩ := Option.bind_eq_some_iff.mp right
        by_cases same : log = other
        · subst other
          have eq : s = t := Option.some.inj (fromLeft.symm.trans fromRight)
          subst t
          simpa only [frontierConflict, beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel] using
            ih (Nat.le_of_succ_le bound) endLeft endRight innerEq (fun eq => distinct (congrArg (List.cons log) eq))
        · have headed (history : List GridPoint) {u : List Nat} (h : readFrame x i suffix history = some u) :
              ∃ a, replay x i suffix (.search .initial) history = some a := by
            by_cases enough : history.length < rounds x
            · simp only [readFrame_eq, enough, ↓reduceIte] at h
              cases eq : replay x i suffix (.search .initial) history with
              | none => simp [eq] at h
              | some a => exact ⟨a, rfl⟩
            · simp [readFrame_eq, enough] at h
          obtain ⟨a, aLog⟩ := headed log fromLeft
          obtain ⟨b, bLog⟩ := headed other fromRight
          simpa only [frontierConflict, beq_iff_eq, same, ↓reduceIte, Nat.add_sub_cancel] using
            traceConflict_correct valid (Nat.le_of_succ_le bound) aLog bLog lengthEq same

end TFNP.OPDC.SliceWalk
