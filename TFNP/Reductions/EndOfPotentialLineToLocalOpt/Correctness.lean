import TFNP.Problems.EndOfPotentialLine
import TFNP.Data.Circuit.Unsigned

/-!
# Local optimization on a line with potential

Complement the potential so that increasing potential lowers the cost.
An isolated vertex has a cost above every active vertex and points to zero,
so it cannot be reported as a local optimum.

## References

Fearnley, Gordon, Mehta and Savani discuss the containment in PLS after
Definition 9 of [Unique End of Potential Line](https://arxiv.org/pdf/1811.03841v1).
-/

namespace TFNP.EndOfPotentialLineToLocalOpt

open LocalOpt (unsigned)

def isolated (x : EndOfPotentialLine.Instance) (v : Bits) : Bool :=
  x.line.successor.eval v == v && x.line.predecessor.eval v == v

def next (x : EndOfPotentialLine.Instance) (v : Bits) : Bits :=
  if isolated x v then x.line.zero else x.line.successor.eval v

def cost (x : EndOfPotentialLine.Instance) (v : Bits) : Bits :=
  isolated x v :: (x.potential.eval v).map Bool.not

def recover (input : EndOfPotentialLine.Instance × LocalOpt.Answer) :
    EndOfPotentialLine.Answer :=
  let (x, a) := input
  if x.valid then
    match a with
    | .invalidInstance => .invalidInstance
    | .vertex v =>
      if EndOfLine.check (x.line, .vertex v) then .line v else .potential v
  else .invalidInstance

structure Layout (x : EndOfPotentialLine.Instance) (target : LocalOpt.Instance) : Prop where
  valid : target.valid = true
  width : target.next.inputWidth = x.line.successor.inputWidth
  next_eval : ∀ v, v.length = x.line.successor.inputWidth → target.next.eval v = next x v
  cost_eval : ∀ v, v.length = x.line.successor.inputWidth → target.cost.eval v = cost x v

private theorem next_length (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (v : Bits) : (next x v).length = x.line.successor.inputWidth := by
  have line := x.valid_line valid
  simp only [EndOfLine.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true,
    beq_iff_eq] at line
  have width := line.1.1.1.1.2
  unfold next
  split
  · exact x.line.successor.zero_length
  · exact (x.line.successor.eval_length v).trans width.symm

private theorem cost_on_isolated {x : EndOfPotentialLine.Instance} (valid : x.valid = true)
    {v : Bits} (inactive : isolated x v = true) :
    unsigned (cost x (next x v)) < unsigned (cost x v) := by
  have zeroActive : isolated x x.line.zero = false := by
    have line := x.valid_line valid
    simp only [EndOfLine.Instance.valid, Bool.and_eq_true, Bool.not_eq_true'] at line
    simp [isolated, line.2]
  have h := LocalOpt.unsigned_lt_pow ((x.potential.eval x.line.zero).map Bool.not)
  simp only [List.length_map, BooleanCircuit.eval_length] at h
  simp only [next, inactive, ↓reduceIte, cost, zeroActive, LocalOpt.unsigned_cons_false,
    LocalOpt.unsigned_cons_true, List.length_map, BooleanCircuit.eval_length]
  omega

theorem correct_of_layout (x : EndOfPotentialLine.Instance) (target : LocalOpt.Instance)
    (layout : x.valid = true → Layout x target) (a : LocalOpt.Answer)
    (h : LocalOpt.IsSolution target a) : EndOfPotentialLine.IsSolution x (recover (x, a)) := by
  by_cases valid : x.valid = true
  · have model := layout valid
    cases a with
    | invalidInstance => simp [LocalOpt.IsSolution, LocalOpt.check, model.valid] at h
    | vertex v =>
      simp only [LocalOpt.IsSolution, LocalOpt.check, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at h
      have hv := h.1.2.trans model.width
      have successor := model.next_eval v hv
      have nondecreasing : unsigned (cost x v) ≤ unsigned (cost x (next x v)) := by
        have hcost := h.2
        unfold LocalOpt.costAt at hcost
        rw [successor, model.cost_eval v hv, model.cost_eval _ (next_length x valid v)] at hcost
        exact hcost
      have active : isolated x v = false := by
        have notIsolated : ¬isolated x v = true := fun inactive =>
          not_lt_of_ge nondecreasing (cost_on_isolated valid inactive)
        simpa using notIsolated
      by_cases mismatch : EndOfLine.check (x.line, .vertex v) = true
      · simp [recover, valid, mismatch, EndOfPotentialLine.IsSolution, EndOfPotentialLine.check]
      · have inverse : x.line.predecessor.eval (x.line.successor.eval v) = v := by
          by_contra bad
          apply mismatch
          simp [EndOfLine.check, x.valid_line valid, hv, bad]
        have moves : x.line.successor.eval v ≠ v := by
          intro same
          rw [same] at inverse
          simp [isolated, same, inverse] at active
        have successorActive : isolated x (x.line.successor.eval v) = false := by
          simp [isolated, inverse, Ne.symm moves]
        have potential : x.value (x.line.successor.eval v) ≤ x.value v := by
          by_contra opposite
          have up : x.value v < x.value (x.line.successor.eval v) := Nat.lt_of_not_ge opposite
          have compare := LocalOpt.unsigned_complement_lt
            (v := x.potential.eval v) (w := x.potential.eval (x.line.successor.eval v))
            (by simp) up
          have mono := nondecreasing
          simp only [next, cost, active, Bool.false_eq_true, ↓reduceIte, successorActive,
            LocalOpt.unsigned_cons_false] at mono
          exact (not_lt_of_ge mono) compare
        simp [recover, valid, mismatch, EndOfPotentialLine.IsSolution, EndOfPotentialLine.check,
          EndOfPotentialLine.Instance.badPotential, hv, inverse, moves.symm, potential]
  · simp [recover, valid, EndOfPotentialLine.IsSolution, EndOfPotentialLine.check]

end TFNP.EndOfPotentialLineToLocalOpt
