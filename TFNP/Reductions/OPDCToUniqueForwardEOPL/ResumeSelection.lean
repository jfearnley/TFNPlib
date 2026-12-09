import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierScan

/-! # Locate the first suspended OPDC slice that requires a new query or an answer -/

namespace TFNP.OPDC.SliceWalk

private def acceptsDone (x : Instance) (i : Nat) (point : GridPoint) : SliceProgress → Bool
  | .search _ => direction x i point == .stay
  | .solved previous => previous == point

private theorem updateFrame_done_iff (x : Instance) (i : Nat) (suffix : GridPoint) (state : SliceProgress)
    (queries : Nat) (point result : GridPoint) :
    updateFrame x i suffix state queries point = .ok (.done result) ↔
      ((queries + 1 == rounds x) && acceptsDone x i point state) = true ∧ result = point := by
  by_cases full : (queries + 1 == rounds x) = true
  · cases state with
    | search bracket =>
      cases step : direction x i point <;>
        simp [updateFrame, acceptQuery, Bracket.accept, finishFrame, acceptsDone, step, full]
      exact eq_comm
    | solved previous =>
      by_cases same : (previous == point) = true
      · obtain rfl := beq_iff_eq.mp same
        simp [updateFrame, acceptQuery, finishFrame, acceptsDone, full]
        exact eq_comm
      · simp [updateFrame, acceptQuery, acceptsDone, full, same]
  · simp only [updateFrame, Bool.and_eq_true, full]
    cases accepted : acceptQuery x i state point with
    | error answer => simp
    | ok state => cases following : nextQuery x i suffix state <;> simp [following]

def frameDone (x : Instance) (point : GridPoint) (frame : QueryFrame) : Bool :=
  (frame.history.length + 1 == rounds x) &&
    replayPacked x frame.axis frame.suffix frame.history false (acceptsDone x frame.axis point)

theorem frameDone_iff (x : Instance) (point result : GridPoint) (frame : QueryFrame) :
    resumeCompact x frame.axis frame.suffix frame.history point = .ok (.done result) ↔
      frameDone x point frame = true ∧ result = point := by
  simp only [resumeCompact, frameDone, replayPacked]
  by_cases rejected : (readReplayCode x frame.axis frame.suffix frame.history == 0) = true
  · simp [rejected]
  · simp only [ite_eq_right rejected, updateFrame_done_iff]

/-- Store one plus the index of the first frame requiring a resume. Zero means every slice completed. -/
def selectResumeFrame (x : Instance) (point : GridPoint) : List QueryFrame → Nat
  | [] => 0
  | frame :: rest =>
    if frameDone x point frame then
      let selected := selectResumeFrame x point rest
      if selected == 0 then 0 else selected + 1
    else 1

theorem selectResumeFrame_le (x : Instance) (point : GridPoint) (frames : List QueryFrame) :
    selectResumeFrame x point frames ≤ frames.length := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
    simp only [selectResumeFrame, List.length_cons]
    split
    · split <;> omega
    · omega

ptime_source_postcondition selectResumeFrame using selectResumeFrame_le

def finishSelectedResume (x : Instance) (point : GridPoint) (frames : List QueryFrame) : Nat → CompactResult
  | 0 => .ok (.done point)
  | index + 1 =>
    match frames[index]? with
    | none => .error .invalidInstance
    | some frame =>
      match resumeCompact x frame.axis frame.suffix frame.history point with
      | .error answer => .error answer
      | .ok (.done point) => .ok (.done point)
      | .ok (.edited keep axis point) => .ok (.edited (keep + (frames.length - (index + 1))) axis point)

private theorem finishSelectedResume_cons (x : Instance) (point : GridPoint) (frame : QueryFrame) (frames : List QueryFrame)
    (index : Nat) : finishSelectedResume x point (frame :: frames) (index + 2) =
      finishSelectedResume x point frames (index + 1) := by
  simp only [finishSelectedResume, List.getElem?_cons_succ, List.length_cons, Nat.succ_sub_succ_eq_sub]

theorem selectedResume_eq (x : Instance) (point : GridPoint) (frames : List QueryFrame) :
    finishSelectedResume x point frames (selectResumeFrame x point frames) = unwindScannedFrames x point frames := by
  induction frames with
  | nil => rfl
  | cons frame rest ih =>
    by_cases done : frameDone x point frame = true
    · have completed := (frameDone_iff x point point frame).mpr ⟨done, rfl⟩
      simp only [selectResumeFrame, done, ↓reduceIte, unwindScannedFrames, completed]
      rw [← ih]
      cases selectResumeFrame x point rest with
      | zero => rfl
      | succ i => exact finishSelectedResume_cons x point frame rest i
    · simp only [selectResumeFrame, ite_eq_right done, finishSelectedResume, List.getElem?_cons_zero, unwindScannedFrames]
      cases resumed : resumeCompact x frame.axis frame.suffix frame.history point with
      | error answer => rfl
      | ok update =>
        cases update with
        | edited keep axis result => simp
        | done result => exact (done ((frameDone_iff x point result frame).mp resumed).1).elim

def selectScannedResume (input : Instance × FrontierScan) : Nat :=
  match input.2.status with
  | .active => selectResumeFrame input.1 input.2.suffix input.2.frames
  | .tooLong | .rejected => 0

def finishScannedResume (input : (Instance × FrontierScan) × Nat) : CompactResult :=
  let ((x, scan), selected) := input
  match scan.status with
  | .tooLong => .error .invalidInstance
  | .rejected => match scan.frames with
    | [] => .error .invalidInstance
    | frame :: _ => .error (failedFrame x frame.axis frame.suffix frame.history)
  | .active => finishSelectedResume x scan.suffix scan.frames selected

theorem finishScannedResume_eq (input : Instance × FrontierScan) :
    finishScannedResume (input, selectScannedResume input) = finishFrontierScan input.1 input.2 := by
  cases status : input.2.status with
  | tooLong => simp only [finishScannedResume, finishFrontierScan, status]
  | rejected =>
    simp only [finishScannedResume, finishFrontierScan, status]
    rfl
  | active => simpa only [finishScannedResume, finishFrontierScan, selectScannedResume, status] using
      selectedResume_eq input.1 input.2.suffix input.2.frames

end TFNP.OPDC.SliceWalk
