import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.PebbleMove

/-! # The potential line of checked pebbling configurations -/

namespace TFNP.ForwardLinePebbling

open PTime.Encoding UniqueForwardEOPL PebbleSchedule

structure Configuration where
  time : Nat
  pebbles : Pebbles
  deriving Repr, DecidableEq, BinaryEncoding

inductive Vertex where
  | source
  | atTime (c : Configuration)
  deriving Repr, DecidableEq, BinaryEncoding

def depth (x : Instance) : Nat := x.potential.outputWidth

def pebbleSlots (x : Instance) : List Unit := x.potential.outputs.map fun _ => ()

@[simp] theorem pebbleSlots_length (x : Instance) : (pebbleSlots x).length = depth x := by
  simp [pebbleSlots, depth, BooleanCircuit.outputWidth]

def lastTime (x : Instance) : Nat := (scheduleInfo (pebbleSlots x)).1

def layout (x : Instance) (t : Nat) : List (Option Nat) :=
  positionsFromRows (scheduleInfo (pebbleSlots x)).2.2 0 t

@[simp] theorem lastTime_eq (x : Instance) : lastTime x = steps (depth x) := by
  simp [lastTime, (scheduleInfo_sizes _).1]

@[simp] theorem layout_eq (x : Instance) (t : Nat) : layout x t = positions (depth x) 0 t := by
  simp [layout, positionsFromRows_eq]

def initial (x : Instance) : Configuration := ⟨0, (pebbleSlots x).map fun _ => none⟩

@[simp] theorem initial_time (x : Instance) : (initial x).time = 0 := rfl

def Configuration.check (x : Instance) (c : Configuration) : Bool :=
  c.time ≤ lastTime x && checkPebbles x (layout x c.time) c.pebbles

def Vertex.potential : Vertex → Nat
  | .source => 0
  | .atTime c => c.time + 1

theorem initial_checked (x : Instance) : (initial x).check x = true := by
  simp [Configuration.check, initial, List.map_const', checkEmptyPebbles]

theorem initial_unique {x : Instance} {c : Configuration} (checked : c.check x = true) (zero : c.time = 0) :
    c = initial x := by
  obtain ⟨t, frame⟩ := c
  change t = 0 at zero
  subst t
  have well := (Bool.and_eq_true_iff.mp checked).2
  have good : List.Forall₂ (fun a b => checkSlot x (a, b) = true) (List.replicate (depth x) none) frame := by
    simpa only [layout_eq, positions_zero] using (checkPebbles_iff _ _ _).mp well
  have allEmpty (n : Nat) (xs : Pebbles)
      (ok : List.Forall₂ (fun a b => checkSlot x (a, b) = true) (List.replicate n none) xs) :
      xs = List.replicate n none := by
    induction n generalizing xs with
    | zero => cases ok; rfl
    | succ n ih =>
      rw [List.replicate_succ] at ok
      cases ok with
      | @cons _ head _ tail h hs =>
        have empty : head = none := by cases head <;> simp_all [checkSlot]
        rw [empty, ih tail hs, List.replicate_succ]
  change (⟨0, frame⟩ : Configuration) = ⟨0, (pebbleSlots x).map fun _ => none⟩
  simpa only [List.map_const', pebbleSlots_length] using congrArg (Configuration.mk 0) (allEmpty _ _ good)

def lastVertex (x : Instance) (c : Configuration) : Bits :=
  vertexAt x (layout x c.time) c.pebbles (reach (depth x))

theorem lastVertex_answer {x : Instance} (valid : x.valid = true) {c : Configuration}
    (checked : c.check x = true) (last : c.time = lastTime x) :
    IsSolution true x (.endOrBadStep (lastVertex x c)) := by
  have support : reach (depth x) = 0 ∨ some (reach (depth x)) ∈ layout x c.time := by
    by_cases empty : depth x = 0
    · exact Or.inl (by simp [empty, reach])
    · exact Or.inr (by simpa only [layout_eq, last, lastTime_eq, Nat.zero_add] using reached_at_end empty 0)
  have active := vertexAt_support valid (Bool.and_eq_true_iff.mp checked).2 support
  change isVertexAt x (reach (depth x)) (lastVertex x c) = true at active
  have step := checkedNext_correct valid active
  have tooHigh : ¬isVertexAt x (reach (depth x) + 1) (x.successor.eval (lastVertex x c)) = true := by
    intro next
    have rank := (isVertexAt_iff _ _ _).mp next |>.2.2
    have bounded := LocalOpt.unsigned_lt_pow (x.potential.eval (x.successor.eval (lastVertex x c)))
    rw [x.potential.eval_length] at bounded
    change x.value (x.successor.eval (lastVertex x c)) < 2 ^ depth x at bounded
    rw [rank, reach_succ_eq_pow] at bounded
    exact (Nat.lt_irrefl _) bounded
  simpa only [checkedNext, tooHigh, Bool.false_eq_true, ↓reduceIte] using step

def advance (x : Instance) (c : Configuration) : Except Answer Configuration :=
  if c.time < lastTime x then
    (move x (layout x c.time) (layout x (c.time + 1)) c.pebbles).map (Configuration.mk (c.time+1))
  else .error (.endOrBadStep (lastVertex x c))

/-- Called for positive times, with time zero connected to the dedicated source. -/
def rewind (x : Instance) (c : Configuration) : Except Answer Configuration :=
  (move x (layout x c.time) (layout x (c.time - 1)) c.pebbles).map (Configuration.mk (c.time-1))

theorem advance_correct {x : Instance} (valid : x.valid = true) {c : Configuration} (checked : c.check x = true) :
    match advance x c with
    | .ok next => next.check x = true ∧ next.time = c.time + 1 ∧ rewind x next = .ok c
    | .error a => IsSolution true x a := by
  obtain ⟨within, pebbles⟩ := Bool.and_eq_true_iff.mp checked
  have within := of_decide_eq_true within
  by_cases more : c.time < lastTime x
  · simp only [advance, more, ↓reduceIte]
    have legal : LegalMove 0 (layout x c.time) (layout x (c.time + 1)) := by
      rw [layout_eq, layout_eq]
      exact positions_step (by simpa only [lastTime_eq] using more) 0
    have law := move_correct valid legal pebbles
    cases action : move x (layout x c.time) (layout x (c.time+1)) c.pebbles with
    | error a =>
      have answer : IsSolution true x a := by simpa only [action] using law
      simpa only [Except.map] using answer
    | ok frame =>
      obtain ⟨next, restore⟩ := action ▸ law
      change (Configuration.mk (c.time+1) frame).check x = true ∧ c.time+1 = c.time+1 ∧
        rewind x ⟨c.time+1, frame⟩ = .ok c
      refine ⟨?_, rfl, ?_⟩
      · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.succ_le_of_lt more), next⟩
      · simp only [rewind, Nat.add_sub_cancel, restore, Except.map]
  · simpa only [advance, more, ↓reduceIte] using lastVertex_answer valid checked (by omega)

theorem rewind_correct {x : Instance} (valid : x.valid = true) {c : Configuration} (checked : c.check x = true)
    (positive : 0 < c.time) :
    match rewind x c with
    | .ok prev => prev.check x = true ∧ prev.time = c.time - 1 ∧ advance x prev = .ok c
    | .error a => IsSolution true x a := by
  obtain ⟨within, pebbles⟩ := Bool.and_eq_true_iff.mp checked
  have within := of_decide_eq_true within
  have earlier : c.time-1 < lastTime x := by omega
  have cancel : c.time-1+1 = c.time := by omega
  have legal : LegalMove 0 (layout x c.time) (layout x (c.time - 1)) := by
    have moves := (positions_step (by simpa only [lastTime_eq] using earlier) 0).reverse
    simpa only [cancel, layout_eq] using moves
  have law := move_correct valid legal pebbles
  unfold rewind
  cases action : move x (layout x c.time) (layout x (c.time-1)) c.pebbles with
  | error a =>
    have answer : IsSolution true x a := by simpa only [action] using law
    simpa only [Except.map] using answer
  | ok frame =>
    obtain ⟨prev, restore⟩ := action ▸ law
    change (Configuration.mk (c.time-1) frame).check x = true ∧ c.time-1 = c.time-1 ∧
      advance x ⟨c.time-1, frame⟩ = .ok c
    refine ⟨?_, rfl, ?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true earlier.le, prev⟩
    · simp only [advance, earlier, ↓reduceIte, cancel, restore, Except.map]

def successor (x : Instance) : Vertex → Vertex
  | .source => .atTime (initial x)
  | .atTime c =>
    if c.check x then
      match advance x c with
      | .ok next => .atTime next
      | .error _ => .atTime c
    else .atTime c

def predecessor (x : Instance) : Vertex → Vertex
  | .source => .source
  | .atTime c =>
    if c.check x then
      if c.time == 0 then .source
      else match rewind x c with
        | .ok prev => .atTime prev
        | .error _ => .atTime c
    else .atTime c

def forwardAnswer (x : Instance) (v : Vertex) : Answer :=
  match v with
  | .source => .invalidInstance
  | .atTime c => match advance x c with
    | .error a => a
    | .ok _ => .invalidInstance

def backwardAnswer (x : Instance) (v : Vertex) : Answer :=
  match v with
  | .source => .invalidInstance
  | .atTime c => match rewind x c with
    | .error a => a
    | .ok _ => .invalidInstance

theorem badSuccessor_answer {x : Instance} (valid : x.valid = true) (v : Vertex)
    (bad : predecessor x (successor x v) ≠ v) : IsSolution true x (forwardAnswer x v) := by
  cases v with
  | source => simp [successor, predecessor, initial_checked] at bad
  | atTime c =>
    by_cases checked : c.check x = true
    · have correctness := advance_correct valid checked
      cases step : advance x c with
      | error a =>
        have answer : IsSolution true x a := by simpa only [step] using correctness
        simpa only [forwardAnswer, step] using answer
      | ok next =>
        obtain ⟨nextOK, time, back⟩ := step ▸ correctness
        have nonzero : next.time ≠ 0 := by omega
        simp [successor, predecessor, checked, step, nextOK, nonzero, back] at bad
    · simp [successor, predecessor, checked] at bad

theorem badPredecessor_answer {x : Instance} (valid : x.valid = true) (v : Vertex)
    (nonzero : v ≠ .source) (bad : successor x (predecessor x v) ≠ v) :
    IsSolution true x (backwardAnswer x v) := by
  cases v with
  | source => contradiction
  | atTime c =>
    by_cases checked : c.check x = true
    · by_cases zero : c.time = 0
      · have eq := initial_unique checked zero
        subst c
        simp [predecessor, successor, initial_checked] at bad
      · have correctness := rewind_correct valid checked (Nat.pos_of_ne_zero zero)
        cases step : rewind x c with
        | error a =>
          have answer : IsSolution true x a := by simpa only [step] using correctness
          simpa only [backwardAnswer, step] using answer
        | ok prev =>
          obtain ⟨prevOK, _, forward⟩ := step ▸ correctness
          simp [successor, predecessor, checked, zero, step, prevOK, forward] at bad
    · simp [successor, predecessor, checked] at bad

theorem successor_potential {x : Instance} (valid : x.valid = true) {v : Vertex}
    (active : successor x v ≠ v) : (successor x v).potential = v.potential + 1 := by
  cases v with
  | source => rfl
  | atTime c =>
    by_cases checked : c.check x = true
    · have correctness := advance_correct valid checked
      cases step : advance x c with
      | ok next =>
        have time := (step ▸ correctness).2.1
        simp [successor, Vertex.potential, checked, step, time]
      | error a => simp [successor, checked, step] at active
    · simp [successor, checked] at active

theorem successor_configuration {x : Instance} (valid : x.valid = true) {v : Vertex} (moved : successor x v ≠ v) :
    ∃ c, successor x v = .atTime c ∧ c.check x = true := by
  cases v with
  | source => exact ⟨initial x, rfl, initial_checked x⟩
  | atTime c =>
    by_cases checked : c.check x = true
    · have correct := advance_correct valid checked
      cases step : advance x c with
      | ok next =>
        have good := (step ▸ correct).1
        exact ⟨next, by simp [successor, checked, step], good⟩
      | error a => simp [successor, checked, step] at moved
    · simp [successor, checked] at moved

private def differingPebbles : Pebbles → Pebbles → Answer
  | some u :: left, some v :: right =>
    if u == v then differingPebbles left right else .overlappingPotentials u v
  | _ :: left, _ :: right => differingPebbles left right
  | _, _ => .invalidInstance

private theorem differingPebbles_correct {x : Instance} (valid : x.valid = true) {slots : List (Option Nat)}
    {left right : Pebbles} (lOK : List.Forall₂ (fun a b => checkSlot x (a, b) = true) slots left)
    (rOK : List.Forall₂ (fun a b => checkSlot x (a, b) = true) slots right) (ne : left ≠ right) :
    IsSolution true x (differingPebbles left right) := by
  induction lOK generalizing right with
  | nil => cases rOK; exact (ne rfl).elim
  | @cons a u slots left head ltail ih =>
    cases rOK with
    | @cons _ v _ right other rtail =>
      cases a with
      | none =>
        cases u <;> cases v <;> simp [checkSlot] at head other
        exact ih rtail (fun same => ne (congrArg (none :: ·) same))
      | some rank =>
        cases u with
        | none => simp [checkSlot] at head
        | some u =>
          cases v with
          | none => simp [checkSlot] at other
          | some v =>
            by_cases same : u = v
            · subst v
              simpa only [differingPebbles, beq_self_eq_true, ↓reduceIte] using
                ih rtail (fun eq => ne (congrArg (some u :: ·) eq))
            · simp only [differingPebbles, beq_iff_eq, same, ↓reduceIte]
              exact collision valid head other same

def overlapAnswer (u v : Vertex) : Answer :=
  match u, v with
  | .atTime left, .atTime right => differingPebbles left.pebbles right.pebbles
  | _, _ => .invalidInstance

theorem overlapAnswer_correct {x : Instance} (valid : x.valid = true) {u v : Vertex}
    (activeU : successor x u ≠ u) (activeV : successor x v ≠ v) (diff : u ≠ v)
    (time : u.potential = v.potential) : IsSolution true x (overlapAnswer u v) := by
  cases u <;> cases v
  · exact (diff rfl).elim
  · simp [Vertex.potential] at time
  · simp [Vertex.potential] at time
  · rename_i left right
    have checkU : left.check x = true := by
      by_contra h
      exact activeU (by simp [successor, h])
    have checkV : right.check x = true := by
      by_contra h
      exact activeV (by simp [successor, h])
    have sameTime : left.time = right.time := by simpa [Vertex.potential] using time
    have ne : left.pebbles ≠ right.pebbles := by
      intro same
      exact diff (congrArg Vertex.atTime (by cases left; cases right; congr))
    have lOK := (checkPebbles_iff _ _ _).mp (Bool.and_eq_true_iff.mp checkU).2
    have rOK := (checkPebbles_iff _ _ _).mp (Bool.and_eq_true_iff.mp checkV).2
    rw [← sameTime] at rOK
    exact differingPebbles_correct valid lOK rOK ne

end TFNP.ForwardLinePebbling
