import TFNP.Problems.SinkOfLine
import TFNP.Problems.Pigeon

/-!
# Pigeon hole map for EndOfLine

Keep the successor on mutually consistent edges and use the identity at
other vertices. Once zero passes the inverse test, the map omits zero and
every collision witnesses a failed successor-then-predecessor equation.

## References

Papadimitriou, [On the complexity of the parity argument](https://doi.org/10.1006/jcss.1994.1004).
-/

namespace TFNP.EndOfLineToPigeon

def inverseAt (x : EndOfLine.Instance) (v : Bits) : Bool :=
  x.predecessor.eval (x.successor.eval v) == v

def redirect (x : EndOfLine.Instance) (v : Bits) : Bits :=
  if inverseAt x v then x.successor.eval v else v

def recover (input : EndOfLine.Instance × Pigeon.Answer) : EndOfLine.Answer :=
  let (x, a) := input
  if x.valid then
    if inverseAt x x.zero then
      match a with
      | .collision u v => .vertex (if inverseAt x u then v else u)
      | _ => .vertex x.zero
    else .vertex x.zero
  else .invalidInstance

private theorem no_preimage_zero (x : EndOfLine.Instance) (valid : x.valid = true)
    (start : inverseAt x x.zero = true) (v : Bits) : redirect x v ≠ x.zero := by
  have checks := valid
  simp only [EndOfLine.Instance.valid, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at checks
  have predZero : x.predecessor.eval x.zero = x.zero := checks.1.2
  have succZero : x.successor.eval x.zero ≠ x.zero := by simpa using checks.2
  intro h
  by_cases inv : inverseAt x v = true
  · have succ : x.successor.eval v = x.zero := by simpa [redirect, inv] using h
    simp only [inverseAt, beq_iff_eq] at inv
    rw [succ, predZero] at inv
    have vZero := inv.symm
    exact succZero (vZero ▸ succ)
  · have vZero : v = x.zero := by simpa [redirect, inv] using h
    exact inv (vZero ▸ start)

private theorem collision_endpoint (x : EndOfLine.Instance) (u v : Bits)
    (same : redirect x u = redirect x v) (distinct : u ≠ v) :
    inverseAt x (if inverseAt x u then v else u) = false := by
  by_cases hu : inverseAt x u = true
  · have hv : inverseAt x v ≠ true := by
      intro both
      have successors : x.successor.eval u = x.successor.eval v := by
        simpa [redirect, hu, both] using same
      simp only [inverseAt, beq_iff_eq] at hu both
      exact distinct (hu.symm.trans (successors ▸ both))
    simp [hu, hv]
  · simp [hu]

/-- The shared recovery map always produces a SinkOfLine answer. -/
theorem sinkOfLine_correct_of_eval (x : EndOfLine.Instance) (target : BooleanCircuit)
    (onHardBranch : x.valid = true → inverseAt x x.zero = true →
      target.validSelfMap = true ∧ target.inputWidth = x.successor.inputWidth ∧
        ∀ v, v.length = x.successor.inputWidth → target.eval v = redirect x v)
    (a : Pigeon.Answer) (h : Pigeon.IsSolution target a) :
    SinkOfLine.IsSolution x (recover (x, a)) := by
  by_cases valid : x.valid = true
  · by_cases start : inverseAt x x.zero = true
    · obtain ⟨wellFormed, width, evaluate⟩ := onHardBranch valid start
      cases a with
      | invalidInstance => simp [Pigeon.IsSolution, Pigeon.check, wellFormed] at h
      | preimageZero v =>
        simp only [Pigeon.IsSolution, Pigeon.check, Bool.and_eq_true, beq_iff_eq] at h
        have targetZero : target.zero = x.zero := by
          change target.inputs.length = x.successor.inputs.length at width
          simp only [EndOfLine.Instance.zero, BooleanCircuit.zero, List.map_const', width]
        exact (no_preimage_zero x valid start v (by
          rw [← evaluate v (h.1.2.trans width), ← targetZero]
          exact h.2)).elim
      | collision u v =>
        simp only [Pigeon.IsSolution, Pigeon.check, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
        have distinct : u ≠ v := by simpa using h.1.2
        have hu := h.1.1.1.2.trans width
        have hv := h.1.1.2.trans width
        have eqn := (evaluate u hu).symm.trans (h.2.trans (evaluate v hv))
        have bad := collision_endpoint x u v eqn distinct
        let point := if inverseAt x u then v else u
        have len : point.length = x.successor.inputWidth := by
          simp [point, apply_ite List.length, hu, hv]
        change SinkOfLine.IsSolution x (recover (x, .collision u v))
        unfold recover SinkOfLine.IsSolution
        simp only [valid, start, ↓reduceIte]
        change (x.valid && point.length == x.successor.inputWidth &&
          !inverseAt x point) = true
        simp [valid, len, show inverseAt x point = false from bad]
    · have bad : x.predecessor.eval (x.successor.eval x.zero) ≠ x.zero := by
        simpa [inverseAt] using start
      have len : x.zero.length = x.successor.inputWidth := x.successor.zero_length
      simp [recover, valid, start, SinkOfLine.IsSolution, SinkOfLine.check, bad, len]
  · simp [recover, valid, SinkOfLine.IsSolution, SinkOfLine.check]

theorem correct_of_eval (x : EndOfLine.Instance) (target : BooleanCircuit)
    (onHardBranch : x.valid = true → inverseAt x x.zero = true →
      target.validSelfMap = true ∧ target.inputWidth = x.successor.inputWidth ∧
        ∀ v, v.length = x.successor.inputWidth → target.eval v = redirect x v)
    (a : Pigeon.Answer) (h : Pigeon.IsSolution target a) :
    EndOfLine.IsSolution x (recover (x, a)) :=
  SinkOfLine.isSolution_endOfLine (sinkOfLine_correct_of_eval x target onHardBranch a h)

end TFNP.EndOfLineToPigeon
