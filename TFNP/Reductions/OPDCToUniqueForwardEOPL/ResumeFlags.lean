import TFNP.Reductions.OPDCToUniqueForwardEOPL.ReplayCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.ResumeSelection

/-! # Collect the completed-frame flags before selecting a resume index -/

namespace TFNP.OPDC.SliceWalk

abbrev ResumeFlagInput := Instance × GridPoint × List QueryFrame

def recordResumeFlag (x : Instance) (point : GridPoint) (flags : Bits) (frame : QueryFrame) : Bits :=
  frameDone x point frame :: flags

def collectResumeFlags (input : ResumeFlagInput) : Bits :=
  input.2.2.foldl (recordResumeFlag input.1 input.2.1) []

def readResumeFlags (input : Instance × FrontierScan) : ResumeFlagInput :=
  let (x, scan) := input
  (x, scan.suffix, match scan.status with | .active => scan.frames | _ => [])

def resumeIndexOfFlags : Bits → Nat
  | [] => 0
  | true :: rest =>
    let selected := resumeIndexOfFlags rest
    if selected == 0 then 0 else selected + 1
  | false :: _ => 1

def selectFromCollectedFlags (flags : Bits) : Nat := resumeIndexOfFlags flags.reverse

private theorem collectedResumeFlags (x : Instance) (point : GridPoint) (frames : List QueryFrame) :
    (collectResumeFlags (x, point, frames)).reverse = frames.map (frameDone x point) := by
  have eq (frames : List QueryFrame) (flags : Bits) :
      (frames.foldl (recordResumeFlag x point) flags).reverse = flags.reverse ++ frames.map (frameDone x point) := by
    induction frames generalizing flags with
    | nil => simp
    | cons frame rest ih =>
      simp only [List.foldl_cons, recordResumeFlag, ih, List.reverse_cons, List.map_cons, List.append_assoc,
        List.singleton_append]
  exact eq frames []

private theorem resumeIndexOfFlags_eq (x : Instance) (point : GridPoint) (frames : List QueryFrame) :
    resumeIndexOfFlags (frames.map (frameDone x point)) = selectResumeFrame x point frames := by
  induction frames with
  | nil => rfl
  | cons frame rest ih => cases flag : frameDone x point frame <;> simp [resumeIndexOfFlags, selectResumeFrame, flag, ih]

theorem selectFromCollectedFlags_eq (input : Instance × FrontierScan) :
    selectFromCollectedFlags (collectResumeFlags (readResumeFlags input)) = selectScannedResume input := by
  rcases input with ⟨x, scan⟩
  cases status : scan.status <;> simp [readResumeFlags, selectFromCollectedFlags, selectScannedResume, status,
    collectedResumeFlags, resumeIndexOfFlags_eq, resumeIndexOfFlags]

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_source_fold_profile collectResumeFlags for collectOPDCResumeFlags at recordResumeFlag as resumeFlagFold

end TFNP.OPDC.SliceWalk
