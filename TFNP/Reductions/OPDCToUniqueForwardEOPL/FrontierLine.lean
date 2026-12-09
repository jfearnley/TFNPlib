import TFNP.Reductions.OPDCToUniqueForwardEOPL.CompactAdvance

/-! # The forward line formed by the scheduled OPDC search -/

namespace TFNP.OPDC.SliceWalk

inductive Vertex where
  | source
  | atFrontier (f : Frontier)
  | sink
  deriving DecidableEq, BEq

def initial (x : Instance) : Frontier := List.replicate x.bounds.length []

def topPoint (x : Instance) (f : Frontier) : Option GridPoint := frontierPoint x x.bounds.length [] f

def topAdvance (x : Instance) (f : Frontier) : Except Answer FrontierStep :=
  restoreUpdate x f (advanceCompact x x.bounds.length [] f)

theorem topAdvance_eq_of_point {x : Instance} {f : Frontier} {p : GridPoint}
    (well : topPoint x f = some p) : topAdvance x f = advance x x.bounds.length [] f :=
  (advanceCompact_eq x x.bounds.length [] f).trans (advanceBounded_eq x.bounds.length []
    (fun log member => (frontierPoint_digits well).2 log.length (List.mem_map_of_mem member)))

/-- Validate the history without returning a copy of the accumulated point. -/
def frontierValid (x : Instance) (remaining : Nat) (suffix : List Nat) : Frontier → Bool
  | [] => remaining == 0 && gridCheck x suffix
  | log :: inside =>
    if remaining == 0 then false else
      let code := readCoordinateCode x (remaining-1) suffix log
      if code == 0 then false else frontierValid x (remaining-1) ((code - 1) :: suffix) inside

theorem frontierValid_eq (x : Instance) (remaining : Nat) (suffix : List Nat) (f : Frontier) :
    frontierValid x remaining suffix f = (frontierPoint x remaining suffix f).isSome := by
  induction f generalizing remaining suffix with
  | nil => simp [frontierValid, frontierPoint]; split <;> simp_all
  | cons log inside ih =>
    simp only [frontierValid, frontierPoint, readFrame, readCoordinate]
    split
    · rfl
    · split <;> simp [ih]

def successor (x : Instance) : Vertex → Vertex
  | .source => .atFrontier (initial x)
  | .sink => .sink
  | .atFrontier f =>
    if frontierValid x x.bounds.length [] f then
      match topAdvance x f with
      | .ok (.more next) => .atFrontier next
      | .ok (.done _) | .error _ => .sink
    else .atFrontier f

theorem successor_atFrontier (x : Instance) (f : Frontier) :
    successor x (.atFrontier f) = match topPoint x f with
      | none => .atFrontier f
      | some _ => match topAdvance x f with
        | .ok (.more next) => .atFrontier next
        | .ok (.done _) | .error _ => .sink := by
  simp only [successor, frontierValid_eq]
  rw [show frontierPoint x x.bounds.length [] f = topPoint x f from rfl]
  cases topPoint x f <;> rfl

def potential (x : Instance) : Vertex → Nat
  | .source | .sink => 0
  | .atFrontier f => frontierClock x f + 1

theorem topPoint_initial {x : Instance} (valid : x.valid = true) : (topPoint x (initial x)).isSome = true :=
  frontierPoint_initial x valid le_rfl (FitsSuffix.top x)

theorem potential_initial (x : Instance) : potential x (.atFrontier (initial x)) = 1 := by
  simp [potential, initial]

private theorem topAdvance_correct {x : Instance} {f : Frontier} {p : GridPoint}
    (valid : x.valid = true) (well : topPoint x f = some p) :
    match topAdvance x f with
    | .ok (.more next) => (topPoint x next).isSome = true ∧ frontierClock x next = frontierClock x f + 1
    | .ok (.done p) => IsSolution x (.fixedPoint (encodePoint x p))
    | .error answer => IsSolution x answer := by
  have law := advance_correct valid le_rfl (FitsSuffix.top x) well
  cases step : topAdvance x f with
  | error answer =>
    rw [topAdvance_eq_of_point well] at step
    rw [step] at law
    exact law
  | ok next =>
    rw [topAdvance_eq_of_point well] at step
    rw [step] at law
    cases next with
    | more g => exact law
    | done p => exact fixedPoint_answer valid law.1 law.2.1

theorem successor_active {x : Instance} {f : Frontier} {p : GridPoint}
    (valid : x.valid = true) (well : topPoint x f = some p) : successor x (.atFrontier f) ≠ .atFrontier f := by
  have law := topAdvance_correct valid well
  cases step : topAdvance x f with
  | error a => simp [successor_atFrontier, well, step]
  | ok next =>
    rw [step] at law
    cases next with
    | more g =>
      intro equal
      have same : g = f := by simpa [successor_atFrontier, well, step] using equal
      have delta := law.2
      simp [same] at delta
    | done p => simp [successor_atFrontier, well, step]

theorem step_increases_or_sink {x : Instance} (valid : x.valid = true) {v : Vertex}
    (active : successor x v ≠ v) :
    successor x v = .sink ∨ potential x (successor x v) = potential x v + 1 := by
  cases v with
  | source => exact Or.inr (potential_initial x)
  | sink => exact Or.inl rfl
  | atFrontier f =>
    cases well : topPoint x f with
    | none => exact (active (by simp [successor_atFrontier, well])).elim
    | some p =>
      have law := topAdvance_correct valid well
      cases step : topAdvance x f with
      | error a => simp [successor_atFrontier, well, step]
      | ok next =>
        rw [step] at law
        cases next with
        | more g => exact Or.inr (by simp [successor_atFrontier, potential, well, step, law.2])
        | done p => simp [successor_atFrontier, well, step]

def endOutcome (x : Instance) : Vertex → Except Answer FrontierStep
  | .source | .sink => .error .invalidInstance
  | .atFrontier f => topAdvance x f

def endAnswer (x : Instance) : Except Answer FrontierStep → Answer
  | .error answer => answer
  | .ok (.done p) => .fixedPoint (encodePoint x p)
  | .ok (.more _) => .invalidInstance

def recoverEnd (x : Instance) (v : Vertex) : Answer := endAnswer x (endOutcome x v)

theorem recoverEnd_correct {x : Instance} (valid : x.valid = true) {v : Vertex}
    (active : successor x v ≠ v)
    (lineEnd : successor x (successor x v) = successor x v ∨ potential x (successor x v) ≤ potential x v) :
    IsSolution x (recoverEnd x v) := by
  cases v with
  | sink => exact (active rfl).elim
  | source =>
    obtain ⟨p, ready⟩ := Option.isSome_iff_exists.mp (topPoint_initial valid)
    rcases lineEnd with stops | falls
    · exact (successor_active valid ready stops).elim
    · have atStart : potential x (successor x .source) = 1 := potential_initial x
      change potential x (successor x .source) ≤ 0 at falls
      omega
  | atFrontier f =>
    cases well : topPoint x f with
    | none => exact (active (by simp [successor_atFrontier, well])).elim
    | some p =>
      have law := topAdvance_correct valid well
      cases step : topAdvance x f with
      | error a => simpa [recoverEnd, endOutcome, endAnswer, step] using law
      | ok next =>
        rw [step] at law
        cases next with
        | done p => simpa [recoverEnd, endOutcome, endAnswer, step] using law
        | more g =>
          obtain ⟨ready, time⟩ := law
          obtain ⟨q, atQ⟩ := Option.isSome_iff_exists.mp ready
          rcases lineEnd with stops | falls
          · have stopped : successor x (.atFrontier g) = .atFrontier g := by
              simpa only [successor_atFrontier, well, step] using stops
            exact (successor_active valid atQ stopped).elim
          · simp [successor_atFrontier, well, step, potential, time] at falls

def recoverOverlap (x : Instance) : Vertex → Vertex → Answer
  | .atFrontier f, .atFrontier g => frontierConflict x x.bounds.length f g
  | _, _ => .invalidInstance

theorem recoverOverlap_correct {x : Instance} (valid : x.valid = true) {v w : Vertex}
    (vActive : successor x v ≠ v) (wActive : successor x w ≠ w) (distinct : v ≠ w)
    (overlap : potential x v = potential x w ∨
      (potential x v < potential x w ∧ potential x w < potential x (successor x v))) :
    IsSolution x (recoverOverlap x v w) := by
  have same : potential x v = potential x w := by
    rcases overlap with same | ⟨above, below⟩
    · exact same
    · rcases step_increases_or_sink valid vActive with sink | inc
      · rw [sink] at below
        exact (Nat.not_lt_zero _ below).elim
      · omega
  cases v with
  | sink => exact (vActive rfl).elim
  | source =>
    cases w with
    | sink => exact (wActive rfl).elim
    | source => exact (distinct rfl).elim
    | atFrontier g => simp [potential] at same
  | atFrontier f =>
    cases w with
    | sink => exact (wActive rfl).elim
    | source => simp [potential] at same
    | atFrontier g =>
      cases pv : topPoint x f with
      | none => exact (vActive (by simp [successor_atFrontier, pv])).elim
      | some p =>
        cases qv : topPoint x g with
        | none => exact (wActive (by simp [successor_atFrontier, qv])).elim
        | some q =>
          exact frontierClock_conflict valid le_rfl pv qv (Nat.add_right_cancel same)
            (fun eq => distinct (congrArg Vertex.atFrontier eq))

end TFNP.OPDC.SliceWalk
