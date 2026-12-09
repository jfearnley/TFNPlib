import TFNP.Reductions.OPDCToUniqueForwardEOPL.SliceTrace

/-! # The boundary between two levels of the scheduled OPDC search -/

namespace TFNP.OPDC.SliceWalk

/-- The suffix for the next lower-dimensional slice. A padded round repeats
the query that produced the already stored fixed point. -/
def nextCoordinate (x : Instance) (i : Nat) : SliceProgress → Option Nat
  | .search b =>
    if b.left i+1 < b.right x i then some (b.mid x i - 1) else none
  | .solved p => some (coord p i)

def nextQuery (x : Instance) (i : Nat) (suffix : List Nat) (state : SliceProgress) : Except Answer (List Nat) :=
  match nextCoordinate x i state with
  | some k => .ok (k :: suffix)
  | none => match state with
    | .search b => .error (b.violation x i)
    | .solved _ => .error .invalidInstance

theorem nextQuery_toOption (x : Instance) (i : Nat) (suffix : List Nat) (state : SliceProgress) :
    (nextQuery x i suffix state).toOption = (nextCoordinate x i state).map (· :: suffix) := by
  cases state with
  | search b => by_cases wide : b.left i+1 < b.right x i <;> simp [nextQuery, nextCoordinate, wide, Except.toOption]
  | solved _ => rfl

theorem nextQuery_correct {x : Instance} {i : Nat} {suffix : List Nat} {state : SliceProgress}
    (valid : x.valid = true) (axis : i < x.bounds.length) (checked : state.Checked x i suffix) :
    match nextQuery x i suffix state with
    | .ok s => ∃ coordinate, s = coordinate :: suffix ∧ coordinate ≤ x.bounds[i]
    | .error answer => IsSolution x answer := by
  cases state with
  | solved p =>
    have fits := checked.1.1
    have pi : i < p.length := fits.length_eq.symm ▸ axis
    have limit := fits.get pi axis
    change p[i] ≤ x.bounds[i] at limit
    refine ⟨coord p i, rfl, ?_⟩
    simpa only [coord, List.getElem?_eq_getElem pi, Option.getD_some] using limit
  | search b =>
    by_cases wide : b.left i+1 < b.right x i
    · obtain ⟨_, limit⟩ := Bracket.mid_bounds checked axis wide
      simp only [nextQuery, nextCoordinate, wide, ↓reduceIte]
      exact ⟨b.mid x i - 1, rfl, by omega⟩
    · have ends : b.left i + 1 = b.right x i := by have := checked.1; omega
      simpa only [nextQuery, nextCoordinate, wide, ↓reduceIte] using Bracket.violation_correct valid axis checked ends

def acceptQuery (x : Instance) (i : Nat) (state : SliceProgress) (point : GridPoint) : Except Answer SliceProgress :=
  match state with
  | .search bracket => .ok (bracket.accept x i point)
  | .solved anchor =>
    if anchor == point then .ok state else .error (duplicateAnswer x i anchor point)

theorem acceptQuery_replay {x : Instance} {i : Nat} {suffix query : List Nat} {state : SliceProgress} {p : GridPoint}
    (valid : x.valid = true) (axis : i < x.bounds.length) (checked : state.Checked x i suffix)
    (request : nextQuery x i suffix state = .ok query) (child : InGrid x p)
    (fixed : fixedAt x i p = true) (inSlice : p.drop i = query) :
    match acceptQuery x i state p with
    | .ok after => replay x i suffix state [p] = some after
    | .error answer => IsSolution x answer := by
  have pi : i < p.length := child.length_eq.symm ▸ axis
  have dropped := List.drop_eq_getElem_cons pi
  have readCoord : coord p i = p[i] := by simp [coord, List.getElem?_eq_getElem pi]
  cases state with
  | search b =>
    by_cases wide : b.left i+1 < b.right x i
    · have subquery : (b.mid x i - 1) :: suffix = query := by simpa [nextQuery, nextCoordinate, wide] using request
      rw [dropped, ← subquery] at inSlice
      obtain ⟨atCoordinate, atSuffix⟩ := List.cons.inj inSlice
      have positive := (Bracket.mid_bounds checked axis wide).1
      have atMid : coord p i + 1 = b.mid x i := by rw [readCoord, atCoordinate]; omega
      have a := queryCheck_iff.mpr ⟨wide, ⟨child, fixed, atSuffix⟩, atMid⟩
      simp [acceptQuery, replay, a]
    · simp [nextQuery, nextCoordinate, wide] at request
  | solved anchor =>
    have subquery : coord anchor i :: suffix = query := Except.ok.inj request
    rw [dropped, ← subquery] at inSlice
    obtain ⟨atCoordinate, atSuffix⟩ := List.cons.inj inSlice
    by_cases same : anchor = p
    · simp [acceptQuery, replay, same]
    · have pFit : SlicePoint x i suffix p := ⟨child, fixed, atSuffix⟩
      have sameSlice := slicePoints_same_query checked.1 pFit (atCoordinate.symm.trans readCoord.symm)
      have positive : 0 < i := by
        cases i with
        | zero => exact (same (by simpa using sameSlice)).elim
        | succ => omega
      simpa only [acceptQuery, beq_iff_eq, same, ↓reduceIte] using
        duplicateAnswer_correct valid checked.1.1 child positive axis.le checked.1.2.1 fixed sameSlice same

end TFNP.OPDC.SliceWalk
