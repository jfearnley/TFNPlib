import TFNP.Problems.LocalOpt
import TFNP.Problems.SinkOfDag

/-! # Local search for a witnessed sink -/

namespace TFNP.SinkOfDagToLocalOpt

open LocalOpt (unsigned)

def next (x : SinkOfDag.Instance) (v : Bits) : Bits :=
  if x.hasEdge v then
    let w := x.successor.eval v
    if x.hasEdge w then w else v
  else x.start

def cost (x : SinkOfDag.Instance) (v : Bits) : Bits :=
  (!x.hasEdge v) :: (x.potential.eval v).map Bool.not

def recover (input : SinkOfDag.Instance × LocalOpt.Answer) : SinkOfDag.Answer :=
  let (x, answer) := input
  if !x.valid then .invalidInstance
  else if !x.hasEdge x.start then .stoppedStart
  else match answer with
    | .invalidInstance => .invalidInstance
    | .vertex v => .beforeSink v

structure Layout (x : SinkOfDag.Instance) (target : LocalOpt.Instance) : Prop where
  valid : target.valid = true
  width : target.next.inputWidth = x.successor.inputWidth
  next_eval : ∀ v, v.length = x.successor.inputWidth → target.next.eval v = next x v
  cost_eval : ∀ v, v.length = x.successor.inputWidth → target.cost.eval v = cost x v

private theorem next_length (x : SinkOfDag.Instance) (valid : x.valid = true)
    (v : Bits) (width : v.length = x.successor.inputWidth) :
    (next x v).length = x.successor.inputWidth := by
  unfold next
  split
  · dsimp only
    split
    · exact x.successor_length valid v
    · exact width
  · exact x.successor.zero_length

private theorem advances_from_stopped {x : SinkOfDag.Instance}
    (start : x.hasEdge x.start = true) {v : Bits} (stopped : x.hasEdge v = false) :
    unsigned (cost x (next x v)) < unsigned (cost x v) := by
  have bound := LocalOpt.unsigned_lt_pow ((x.potential.eval x.start).map Bool.not)
  simp only [List.length_map, BooleanCircuit.eval_length] at bound
  simp only [next, cost, start, stopped, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte, LocalOpt.unsigned_cons_false, LocalOpt.unsigned_cons_true, List.length_map,
    BooleanCircuit.eval_length]
  omega

private theorem advances_along_edge {x : SinkOfDag.Instance} {v : Bits}
    (ongoing : x.hasEdge v = true) (further : x.hasEdge (x.successor.eval v) = true) :
    unsigned (cost x (next x v)) < unsigned (cost x v) := by
  have increases : unsigned (x.potential.eval v) < unsigned (x.potential.eval (x.successor.eval v)) :=
    decide_eq_true_eq.mp ongoing
  have widths := (x.potential.eval_length v).trans (x.potential.eval_length (x.successor.eval v)).symm
  have h := LocalOpt.unsigned_complement_lt widths increases
  simpa only [next, ongoing, further, ↓reduceIte, cost, Bool.not_true,
    LocalOpt.unsigned_cons_false] using h

theorem correct_of_layout (x : SinkOfDag.Instance) (target : LocalOpt.Instance)
    (layout : x.valid = true → Layout x target) (a : LocalOpt.Answer)
    (h : LocalOpt.IsSolution target a) : SinkOfDag.IsSolution x (recover (x, a)) := by
  by_cases valid : x.valid = true
  · by_cases start : x.hasEdge x.start = true
    · have model := layout valid
      cases a with
      | invalidInstance => simp [LocalOpt.IsSolution, LocalOpt.check, model.valid] at h
      | vertex v =>
        simp only [LocalOpt.IsSolution, LocalOpt.check, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq] at h
        have width := h.1.2.trans model.width
        have nondecreasing : unsigned (cost x v) ≤ unsigned (cost x (next x v)) := by
          have hCost := h.2
          unfold LocalOpt.costAt at hCost
          rw [model.next_eval v width, model.cost_eval v width, model.cost_eval _
            (next_length x valid v width)] at hCost
          exact hCost
        have ongoing : x.hasEdge v = true := by
          cases active : x.hasEdge v with
          | true => rfl
          | false => exact (not_lt_of_ge nondecreasing (advances_from_stopped start active)).elim
        have stopped : ¬ x.hasEdge (x.successor.eval v) = true := fun active =>
          not_lt_of_ge nondecreasing (advances_along_edge ongoing active)
        simp [recover, SinkOfDag.IsSolution, SinkOfDag.check, valid, start, width, ongoing, stopped]
    · simp [recover, SinkOfDag.IsSolution, SinkOfDag.check, valid, start]
  · simp [recover, SinkOfDag.IsSolution, SinkOfDag.check, valid]

end TFNP.SinkOfDagToLocalOpt
