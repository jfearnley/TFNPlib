import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierAdvance

/-! # Record a single added query and reconstruct the frontier once -/

namespace TFNP.OPDC.SliceWalk

inductive FrontierUpdate where
  | edited (keep axis : Nat) (point : GridPoint)
  | done (point : GridPoint)

def restoreUpdate (x : Instance) (f : Frontier) : Except Answer FrontierUpdate → Except Answer FrontierStep
  | .error a => .error a
  | .ok (.done p) => .ok (.done p)
  | .ok (.edited keep axis point) =>
    let log := f[keep]?.getD [] ++ [point]
    .ok (.more (f.take keep ++ log :: emptyHistories (x.bounds.take axis)))

def updateFrame (x : Instance) (axis : Nat) (suffix : List Nat) (state : SliceProgress)
    (queries : Nat) (point : GridPoint) : Except Answer FrontierUpdate :=
  match acceptQuery x axis state point with
  | .error a => .error a
  | .ok updated =>
    if queries + 1 == rounds x then
      match finishFrame x axis updated with
      | .error a => .error a
      | .ok p => .ok (.done p)
    else
      match nextQuery x axis suffix updated with
      | .error a => .error a
      | .ok _ => .ok (.edited 0 axis point)

private theorem restore_frame (x : Instance) (i : Nat) (suffix : List Nat) (state : SliceProgress)
    (log : List GridPoint) (p : GridPoint) (inner : Frontier) :
    restoreUpdate x (log :: inner) (updateFrame x i suffix state log.length p) = advanceFrame x i suffix state log p := by
  simp only [advanceFrame, updateFrame, List.length_append, List.length_cons, List.length_nil]
  cases check : acceptQuery x i state p with
  | error a => rfl
  | ok updated =>
    by_cases full : (log.length + 1 == rounds x) = true
    · simp only [full, ↓reduceIte]
      cases finishFrame x i updated <;> rfl
    · simp only [ite_eq_right full]
      cases nextQuery x i suffix updated <;> rfl

def resumeCompact (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (p : GridPoint) : Except Answer FrontierUpdate :=
  replayPacked x i suffix log (.error .invalidInstance) fun state => updateFrame x i suffix state log.length p

private theorem restore_resume (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (p : GridPoint) (inner : Frontier) :
    restoreUpdate x (log :: inner) (resumeCompact x i suffix log p) = resumeFrame x i suffix log p := by
  rw [resumeCompact, replayPacked_eq, resumeFrame, replayAs_eq, replayAs_eq]
  cases replay x i suffix (.search .initial) log with
  | none => rfl
  | some state => exact restore_frame x i suffix state log p inner

def advanceCompact (x : Instance) (remaining : Nat) (suffix : List Nat) : Frontier → Except Answer FrontierUpdate
  | [] => .ok (.done suffix)
  | log :: inner =>
    let i := remaining - 1
    if log.length < rounds x then
      let code := readCoordinateCode x i suffix log
      if code == 0 then .error (failedFrame x i suffix log) else
        match advanceCompact x i ((code - 1) :: suffix) inner with
        | .error answer => .error answer
        | .ok (.edited keep axis point) => .ok (.edited (keep + 1) axis point)
        | .ok (.done p) => resumeCompact x i suffix log p
    else .error .invalidInstance

theorem advanceCompact_eq (x : Instance) (remaining : Nat) (suffix : List Nat) (f : Frontier) :
    restoreUpdate x f (advanceCompact x remaining suffix f) = advanceBounded x remaining suffix f := by
  induction f generalizing remaining suffix with
  | nil => rfl
  | cons log inner ih =>
    simp only [advanceCompact, advanceBounded, readCoordinate]
    split
    · split
      · rfl
      · dsimp only
        generalize remaining - 1 = i
        generalize (readCoordinateCode x i suffix log - 1) :: suffix = query
        rw [← ih i query]
        cases advanceCompact x i query inner with
        | error answer => rfl
        | ok result =>
          cases result with
          | edited keep axis point => rfl
          | done p => exact restore_resume x i suffix log p inner
    · rfl

end TFNP.OPDC.SliceWalk
