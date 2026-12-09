import TFNP.Reductions.OPDCToUniqueForwardEOPL.CompactAdvance

/-! # Scan the query histories before completing the suspended slices -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding

abbrev CompactResult := Except Answer FrontierUpdate

structure QueryFrame where
  axis : Nat
  suffix : GridPoint
  history : List GridPoint
  deriving BinaryEncoding

inductive ScanStatus where
  | active
  | rejected
  | tooLong
  deriving DecidableEq, BinaryEncoding

structure FrontierScan where
  status : ScanStatus
  remaining : Nat
  suffix : GridPoint
  frames : List QueryFrame
  deriving BinaryEncoding

def scanFrame (x : Instance) (scan : FrontierScan) (log : List GridPoint) : FrontierScan :=
  match scan.status with
  | .active =>
    let i := scan.remaining - 1
    if log.length < rounds x then
      let frame := ⟨i, scan.suffix, log⟩
      let code := readCoordinateCode x i scan.suffix log
      if code == 0 then ⟨.rejected, i, scan.suffix, frame :: scan.frames⟩
      else ⟨.active, i, (code - 1) :: scan.suffix, frame :: scan.frames⟩
    else ⟨.tooLong, i, scan.suffix, scan.frames⟩
  | .rejected | .tooLong => scan

def resumeScannedFrame (x : Instance) (result : CompactResult) (frame : QueryFrame) : CompactResult :=
  match result with
  | .error answer => .error answer
  | .ok (.edited keep axis point) => .ok (.edited (keep + 1) axis point)
  | .ok (.done point) => resumeCompact x frame.axis frame.suffix frame.history point

private theorem scanFrame_blocked (x : Instance) (scan : FrontierScan) (blocked : scan.status ≠ .active) (f : Frontier) :
    f.foldl (scanFrame x) scan = scan := by
  have frozen (log : List GridPoint) : scanFrame x scan log = scan := by
    cases status : scan.status with
    | active => exact (blocked status).elim
    | rejected | tooLong => simp only [scanFrame, status]
  induction f with
  | nil => rfl
  | cons log inside ih => rw [List.foldl_cons, frozen, ih]

private theorem resumeError (x : Instance) (answer : Answer) (frames : List QueryFrame) :
    frames.foldl (resumeScannedFrame x) (.error answer) = .error answer := by
  induction frames with
  | nil => rfl
  | cons frame rest ih => exact ih

/-- Once a resume supplies a new query, the unfinished outer frames only determine its index. -/
def unwindScannedFrames (x : Instance) : GridPoint → List QueryFrame → CompactResult
  | point, [] => .ok (.done point)
  | point, frame :: rest =>
    match resumeCompact x frame.axis frame.suffix frame.history point with
    | .error answer => .error answer
    | .ok (.edited keep axis point) => .ok (.edited (keep + rest.length) axis point)
    | .ok (.done point) => unwindScannedFrames x point rest

private theorem resumeEdited (x : Instance) (keep axis : Nat) (point : GridPoint) (frames : List QueryFrame) :
    frames.foldl (resumeScannedFrame x) (.ok (.edited keep axis point)) = .ok (.edited (keep + frames.length) axis point) := by
  induction frames generalizing keep with
  | nil => rfl
  | cons frame rest ih =>
    simp only [List.foldl_cons, resumeScannedFrame, ih, List.length_cons]
    congr 2
    omega

theorem unwindScannedFrames_eq (x : Instance) (point : GridPoint) (frames : List QueryFrame) :
    unwindScannedFrames x point frames = frames.foldl (resumeScannedFrame x) (.ok (.done point)) := by
  induction frames generalizing point with
  | nil => rfl
  | cons frame rest ih =>
    simp only [unwindScannedFrames, List.foldl_cons, resumeScannedFrame]
    cases resumeCompact x frame.axis frame.suffix frame.history point with
    | error answer => exact (resumeError x answer rest).symm
    | ok update =>
      cases update with
      | edited keep axis point => exact (resumeEdited x keep axis point rest).symm
      | done point => exact ih point

def finishFrontierScan (x : Instance) (scan : FrontierScan) : CompactResult :=
  match scan.status with
  | .tooLong => .error .invalidInstance
  | .rejected => match scan.frames with
    | [] => .error .invalidInstance
    | frame :: _ => .error (failedFrame x frame.axis frame.suffix frame.history)
  | .active => unwindScannedFrames x scan.suffix scan.frames

private theorem foldScan_eq (x : Instance) (remaining : Nat) (suffix : GridPoint) (f : Frontier) (frames : List QueryFrame) :
    finishFrontierScan x (f.foldl (scanFrame x) ⟨.active, remaining, suffix, frames⟩) =
      frames.foldl (resumeScannedFrame x) (advanceCompact x remaining suffix f) := by
  induction f generalizing remaining suffix frames with
  | nil => exact unwindScannedFrames_eq x suffix frames
  | cons log inside ih =>
    let i := remaining - 1
    let frame : QueryFrame := ⟨i, suffix, log⟩
    by_cases short : log.length < rounds x
    · by_cases rejected : (readCoordinateCode x i suffix log == 0) = true
      · have blocked : (⟨ScanStatus.rejected, i, suffix, frame :: frames⟩ : FrontierScan).status ≠ .active := by
          change ScanStatus.rejected ≠ .active
          decide
        simp only [List.foldl_cons, scanFrame, advanceCompact, short, ↓reduceIte, ← show i = remaining - 1 from rfl, rejected]
        rw [scanFrame_blocked x _ blocked, resumeError]
        rfl
      · simp only [List.foldl_cons, scanFrame, advanceCompact, short, ↓reduceIte, ← show i = remaining - 1 from rfl,
          ite_eq_right rejected]
        rw [ih]
        rfl
    · have blocked : (⟨ScanStatus.tooLong, i, suffix, frames⟩ : FrontierScan).status ≠ .active := by
        change ScanStatus.tooLong ≠ .active
        decide
      simp only [List.foldl_cons, scanFrame, advanceCompact, ite_eq_right short, ← show i = remaining - 1 from rfl]
      rw [scanFrame_blocked x _ blocked, resumeError]
      rfl

def scanFrontier (input : Instance × Frontier) : FrontierScan :=
  input.2.foldl (scanFrame input.1) ⟨.active, input.1.bounds.length, [], []⟩

theorem scanFrontier_eq (input : Instance × Frontier) :
    finishFrontierScan input.1 (scanFrontier input) = advanceCompact input.1 input.1.bounds.length [] input.2 :=
  foldScan_eq input.1 input.1.bounds.length [] input.2 []

end TFNP.OPDC.SliceWalk
