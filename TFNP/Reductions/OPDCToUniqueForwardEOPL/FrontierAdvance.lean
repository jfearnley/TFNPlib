import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrameFinish
import TFNP.Reductions.OPDCToUniqueForwardEOPL.IndexedReplay

/-! # Advancing the scheduled OPDC search by one leaf query -/

namespace TFNP.OPDC.SliceWalk

inductive FrontierStep where
  | more (frontier : Frontier)
  | done (point : GridPoint)

def emptyHistories : List Nat → Frontier
  | [] => []
  | _ :: axes => [] :: emptyHistories axes

theorem emptyHistories_eq (axes : List Nat) : emptyHistories axes = List.replicate axes.length [] := by
  induction axes with
  | nil => rfl
  | cons _ rest ih => simp [emptyHistories, ih, List.replicate_succ]

def advanceFrame (x : Instance) (i : Nat) (suffix : List Nat) (state : SliceProgress)
    (log : List GridPoint) (point : GridPoint) : Except Answer FrontierStep :=
  match acceptQuery x i state point with
  | .error answer => .error answer
  | .ok updated =>
    let nextLog := log ++ [point]
    if nextLog.length == rounds x then
      match finishFrame x i updated with
      | .ok p => .ok (.done p)
      | .error answer => .error answer
    else
      match nextQuery x i suffix updated with
      | .ok _ => .ok (.more (nextLog :: emptyHistories (x.bounds.take i)))
      | .error answer => .error answer

def advance (x : Instance) (remaining : Nat) (suffix : List Nat) : Frontier → Except Answer FrontierStep
  | [] => .ok (.done suffix)
  | log :: inner =>
    let i := remaining-1
    match replay x i suffix (.search .initial) log with
    | none => .error .invalidInstance
    | some state =>
      match nextQuery x i suffix state with
      | .error answer => .error answer
      | .ok query =>
        match advance x i query inner with
        | .error answer => .error answer
        | .ok (.more updated) => .ok (.more (log :: updated))
        | .ok (.done point) => advanceFrame x i suffix state log point

theorem advanceFrame_correct {x : Instance} {i : Nat} {suffix query : List Nat} {state : SliceProgress}
    {log : List GridPoint} {p : GridPoint} (valid : x.valid = true) (axis : i < x.bounds.length)
    (fits : FitsSuffix x (i+1) suffix) (len : log.length < rounds x)
    (traced : replay x i suffix (.search .initial) log = some state)
    (request : nextQuery x i suffix state = .ok query) (child : InGrid x p)
    (fixed : fixedAt x i p = true) (inSlice : p.drop i = query) :
    match advanceFrame x i suffix state log p with
    | .ok (.more f) => (frontierPoint x (i+1) suffix f).isSome = true ∧
        frontierClock x f = rounds x ^ i * (log.length+1)
    | .ok (.done q) => InGrid x q ∧ fixedAt x (i+1) q = true ∧ q.drop (i+1) = suffix ∧ log.length+1 = rounds x
    | .error answer => IsSolution x answer := by
  have initial : SliceProgress.Checked x i suffix (.search Bracket.initial) := Bracket.initial_checked x i suffix
  have oldOK := replay_checked initial traced
  have accepted := acceptQuery_replay valid axis oldOK request child fixed inSlice
  cases h : acceptQuery x i state p with
  | error e => simpa [advanceFrame, h] using accepted
  | ok updated =>
    rw [h] at accepted
    have traceNew : replay x i suffix (.search .initial) (log ++ [p]) = some updated := by
      simpa only [replay_append, traced, Option.bind_some] using accepted
    by_cases full : log.length + 1 = rounds x
    · have final := finishFrame_correct valid axis (by simpa using full) traceNew
      cases finish : finishFrame x i updated with
      | error e => simpa [advanceFrame, h, full, finish] using final
      | ok q =>
        rw [finish] at final
        simpa [advanceFrame, h, full, finish] using And.intro final.1 (And.intro final.2.1 (And.intro final.2.2 full))
    · have updatedOK := replay_checked initial traceNew
      have queryOK := nextQuery_correct valid axis updatedOK
      cases newQuery : nextQuery x i suffix updated with
      | error e => simpa [advanceFrame, h, full, newQuery] using queryOK
      | ok s =>
        have nextLen : log.length + 1 < rounds x := by omega
        have read : readFrame x i suffix (log ++ [p]) = some s := by
          simp [readFrame_eq, nextLen, traceNew, newQuery, Except.toOption]
        have nextFits := readFrame_fits valid axis fits read
        have init := frontierPoint_initial x valid (Nat.le_of_lt axis) nextFits
        have frontierOK : (frontierPoint x (i+1) suffix ((log ++ [p]) :: List.replicate i [])).isSome = true := by
          simpa only [frontierPoint, beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, read,
            Option.bind_some] using init
        have time : frontierClock x ((log ++ [p]) :: List.replicate i []) = rounds x ^ i * (log.length+1) := by
          simp [frontierClock_cons]
        simpa [advanceFrame, h, full, newQuery, emptyHistories_eq, min_eq_left axis.le] using
          And.intro frontierOK time

theorem readFrame_replays {x : Instance} {i : Nat} {suffix query : List Nat} {log : List GridPoint}
    (read : readFrame x i suffix log = some query) :
    ∃ state, replay x i suffix (.search .initial) log = some state ∧ nextQuery x i suffix state = .ok query := by
  have len := readFrame_round read
  simp only [readFrame_eq, len, ↓reduceIte] at read
  cases state : replay x i suffix (.search .initial) log with
  | none => simp [state] at read
  | some s =>
    refine ⟨s, rfl, ?_⟩
    cases response : nextQuery x i suffix s with
    | error e => simp [state, response, Except.toOption] at read
    | ok t => simpa [state, response, Except.toOption] using read

theorem advance_correct {x : Instance} {remaining : Nat} {suffix : List Nat} {f : Frontier} {leaf : GridPoint}
    (valid : x.valid = true) (bound : remaining ≤ x.bounds.length) (fits : FitsSuffix x remaining suffix)
    (frontier : frontierPoint x remaining suffix f = some leaf) :
    match advance x remaining suffix f with
    | .ok (.more next) => (frontierPoint x remaining suffix next).isSome = true ∧
        frontierClock x next = frontierClock x f + 1
    | .ok (.done p) => InGrid x p ∧ fixedAt x remaining p = true ∧ p.drop remaining = suffix ∧
        frontierClock x f + 1 = rounds x ^ remaining
    | .error answer => IsSolution x answer := by
  induction f generalizing remaining suffix with
  | nil =>
    cases remaining with
    | zero =>
      have full : InGrid x suffix := by simpa [FitsSuffix, InGrid] using fits
      exact ⟨full, rfl, rfl, rfl⟩
    | succ i => contradiction
  | cons log inside ih =>
    cases remaining with
    | zero => contradiction
    | succ i =>
      obtain ⟨query, read, below⟩ := Option.bind_eq_some_iff.mp frontier
      obtain ⟨state, traced, request⟩ := readFrame_replays read
      simp only [Nat.add_sub_cancel] at read below traced request
      have axis : i < x.bounds.length := Nat.lt_of_succ_le bound
      have innerFits := readFrame_fits valid axis fits read
      have sub := ih axis.le innerFits below
      have innerLength := (frontierPoint_digits below).1
      simp only [advance, Nat.add_sub_cancel, traced, request]
      cases step : advance x i query inside with
      | error a => simpa only [step] using sub
      | ok outcome =>
        rw [step] at sub
        cases outcome with
        | more next =>
          have ⟨ready, clock⟩ := sub
          cases atNext : frontierPoint x i query next with
          | none => simp [atNext] at ready
          | some nextPoint =>
            have nextLength := (frontierPoint_digits atNext).1
            have time : frontierClock x (log :: next) = frontierClock x (log :: inside)+1 := by
              rw [frontierClock_cons, frontierClock_cons, nextLength, innerLength, clock, Nat.add_right_comm]
            exact ⟨by simp [frontierPoint, read, atNext], time⟩
        | done p =>
          dsimp only
          obtain ⟨pFits, pFixed, pSuffix, innerDone⟩ := sub
          have next := advanceFrame_correct valid axis fits (readFrame_round read) traced request pFits pFixed pSuffix
          cases result : advanceFrame x i suffix state log p with
          | error e => simpa only [result] using next
          | ok outcome =>
            rw [result] at next
            cases outcome with
            | more updated =>
              obtain ⟨ready, clock⟩ := next
              refine ⟨ready, ?_⟩
              rw [clock, frontierClock_cons, innerLength, Nat.mul_add, Nat.mul_one]
              omega
            | done q =>
              obtain ⟨qFits, qFixed, qSuffix, roundsDone⟩ := next
              refine ⟨qFits, qFixed, qSuffix, ?_⟩
              have full := congrArg (fun n => rounds x ^ i * n) roundsDone.symm
              rw [frontierClock_cons, innerLength, Nat.pow_succ, full, Nat.mul_add, Nat.mul_one]
              omega

/-- Repeat the local query only when it may supply an error witness. -/
def failedFrame (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) : Answer :=
  replayPacked x i suffix log .invalidInstance fun state =>
    match nextQuery x i suffix state with
    | .error a => a
    | .ok _ => .invalidInstance

private theorem failedFrame_eq (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) :
    failedFrame x i suffix log = match replay x i suffix (.search .initial) log with
      | none => .invalidInstance
      | some state => match nextQuery x i suffix state with
        | .error a => a
        | .ok _ => .invalidInstance := by
  let finish (state : SliceProgress) : Answer := match nextQuery x i suffix state with
    | .error a => a
    | .ok _ => .invalidInstance
  refine (replayPacked_eq x i suffix log .invalidInstance finish).trans ?_
  rw [replayAs_eq]
  cases replay x i suffix (.search .initial) log <;> rfl

/-- Reconstruct the bracket at the first completed query on the return path. -/
def resumeFrame (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (p : GridPoint) : Except Answer FrontierStep :=
  replayAs x i suffix (.error .invalidInstance) (fun state => advanceFrame x i suffix state log p) (.search .initial) log

/-- Carry just the selected coordinates while descending through the query history. -/
def advanceBounded (x : Instance) (remaining : Nat) (suffix : List Nat) : Frontier → Except Answer FrontierStep
  | [] => .ok (.done suffix)
  | log :: inner =>
    let i := remaining - 1
    if log.length < rounds x then
      match readCoordinate x i suffix log with
      | none => .error (failedFrame x i suffix log)
      | some k =>
        match advanceBounded x i (k :: suffix) inner with
        | .error answer => .error answer
        | .ok (.more updated) => .ok (.more (log :: updated))
        | .ok (.done p) => resumeFrame x i suffix log p
    else .error .invalidInstance

/-- The bounded transition agrees when all histories fit the scheduled number of rounds. -/
theorem advanceBounded_eq {x : Instance} (remaining : Nat) (suffix : List Nat) {f : Frontier}
    (short : ∀ log ∈ f, log.length < rounds x) : advanceBounded x remaining suffix f = advance x remaining suffix f := by
  induction f generalizing remaining suffix with
  | nil => rfl
  | cons log inner ih =>
    have len := short log List.mem_cons_self
    have read := readFrame_eq x (remaining - 1) suffix log
    simp only [advanceBounded, advance, len, ↓reduceIte]
    generalize remaining - 1 = i at read ⊢
    simp only [readFrame, len, ↓reduceIte] at read
    cases traced : replay x i suffix (.search .initial) log with
    | none =>
      rw [traced] at read
      cases coord : readCoordinate x i suffix log <;> simp_all [failedFrame_eq]
    | some state =>
      rw [traced] at read
      cases next : nextQuery x i suffix state with
      | error a =>
        simp only [next, Except.toOption] at read
        cases coord : readCoordinate x i suffix log <;> simp_all [failedFrame_eq]
      | ok query =>
        simp only [next, Except.toOption] at read
        simp only [next]
        cases coord : readCoordinate x i suffix log with
        | none => simp [coord] at read
        | some k =>
          have eq : k :: suffix = query := by simpa [coord] using read
          simp only [eq, ih i query (fun l hl => short l (List.mem_cons_of_mem _ hl))]
          cases advance x i query inner with
          | error _ => rfl
          | ok result => cases result <;> simp [resumeFrame, replayAs_eq, traced]

end TFNP.OPDC.SliceWalk
