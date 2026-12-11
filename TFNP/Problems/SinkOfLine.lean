import TFNP.Problems.EndOfLine

/-!
# SinkOfLine

Reuse EndOfLine's circuits, designated zero, and encodings. A vertex answer
witnesses a failure of the successor-then-predecessor equation. Malformed
inputs accept the same explicit answer as EndOfLine.

## References

Ghentiyala and Li, Definition 2.9 of
[Hierarchies within TFNP: building blocks and collapses](https://eccc.weizmann.ac.il/report/2025/123/revision/1/download).
-/

namespace TFNP.SinkOfLine

abbrev Instance := EndOfLine.Instance
abbrev Answer := EndOfLine.Answer

/-! ## Search problem -/

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .vertex v) =>
      x.valid && v.length == x.successor.inputWidth &&
        !(x.predecessor.eval (x.successor.eval v) == v)

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

/-- The forward inconsistency is also an EndOfLine answer. -/
theorem isSolution_endOfLine {x : Instance} {a : Answer} (h : IsSolution x a) :
    EndOfLine.IsSolution x a := by
  cases a with
  | invalidInstance => exact h
  | vertex v =>
    simp only [IsSolution, check, Bool.and_eq_true] at h
    simp only [EndOfLine.IsSolution, EndOfLine.check, Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨h.1, Or.inl h.2⟩

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := EndOfLine.problem.encoding
  answerEncoding := EndOfLine.problem.answerEncoding
  IsSolution := IsSolution
  answerBound := EndOfLine.problem.answerBound
  answer_length_le x a h := EndOfLine.problem.answer_length_le x a (isSolution_endOfLine h)

/-! ## Solution verifier -/

ptime_compile_compact check

def verifier : Verifier problem where
  check := check
  input := EndOfLine.verifier.input
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

/-! ## Totality -/

theorem total : Total problem := by
  intro x
  by_cases valid : x.valid = true
  · obtain ⟨v, width, mismatch⟩ := x.exists_successor_mismatch valid
    refine ⟨.vertex v, ?_⟩
    change check (x, .vertex v) = true
    simp [check, valid, width, mismatch]
  · refine ⟨.invalidInstance, ?_⟩
    change check (x, .invalidInstance) = true
    simp [check, valid]

end TFNP.SinkOfLine

namespace TFNP

def sinkOfLine : TFNPProblem := ⟨⟨SinkOfLine.problem, ⟨SinkOfLine.verifier⟩⟩, SinkOfLine.total⟩

end TFNP
