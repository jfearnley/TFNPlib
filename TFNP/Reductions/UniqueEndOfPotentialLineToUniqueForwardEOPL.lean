import TFNP.Problems.UniqueEndOfPotentialLine
import TFNP.Problems.UniqueForwardEOPL

/-! # UniqueEndOfPotentialLine reduces to UniqueForwardEOPL

Keep the successor and potential circuits. To recover a solution, check the
discarded predecessor on the forward edge supplied by the answer.
-/

namespace TFNP.UniqueEndOfPotentialLineToUniqueForwardEOPL

open PTime.Encoding
open UniqueEndOfPotentialLine (Instance Answer)

def build (x : Instance) : UniqueForwardEOPL.Instance := ⟨x.line.successor, x.potential⟩

def recover (input : Instance × UniqueForwardEOPL.Answer) : Answer :=
  let (x, a) := input
  if !x.valid then .inherited .invalidInstance else
    match a with
    | .invalidInstance => .inherited .invalidInstance
    | .overlappingPotentials v w => .overlappingPotentials v w
    | .endOrBadStep v =>
      let y := x.line.successor.eval v
      if x.line.predecessor.eval y != v then .inherited (.line v)
      else if x.line.successor.eval y == y then .inherited (.line y)
      else .inherited (.potential v)

theorem build_valid {x : Instance} (h : x.valid = true) : (build x).valid = true := by
  have line := x.valid_line h
  simp only [EndOfPotentialLine.Instance.valid, Bool.and_eq_true, beq_iff_eq] at h
  simp only [EndOfLine.Instance.valid, Bool.and_eq_true] at line
  simp only [UniqueForwardEOPL.Instance.valid, build, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨⟨line.1.1.1.1, h.1.1.2⟩, h.1.2⟩, line.2⟩, h.2⟩

theorem correct (x : Instance) (a : UniqueForwardEOPL.Answer)
    (h : UniqueForwardEOPL.IsSolution false (build x) a) :
    UniqueEndOfPotentialLine.IsSolution x (recover (x, a)) := by
  cases valid : x.valid with
  | false => simp [recover, valid, UniqueEndOfPotentialLine.IsSolution,
      UniqueEndOfPotentialLine.check, EndOfPotentialLine.check]
  | true =>
    have line := x.valid_line valid
    have targetValid := build_valid valid
    have succValid : x.line.successor.validSelfMap = true := by
      simp only [EndOfLine.Instance.valid, Bool.and_eq_true] at line
      exact line.1.1.1.1
    have same : x.line.successor.outputWidth = x.line.successor.inputWidth := by
      exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp succValid).2).symm
    cases a with
    | invalidInstance =>
      simp [UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkWith, build_valid valid] at h
    | overlappingPotentials v w =>
      simp only [UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkWith, targetValid, Bool.true_and,
        Bool.not_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
      simp only [recover, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        UniqueEndOfPotentialLine.IsSolution, UniqueEndOfPotentialLine.check, Bool.true_and,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      obtain ⟨⟨⟨⟨⟨wv, ww⟩, different⟩, left⟩, right⟩, ranks⟩ := h
      refine ⟨⟨⟨⟨⟨wv, ww⟩, ?_⟩, ?_⟩, ?_⟩, ranks⟩
      · simpa using different
      · simpa [build] using left
      · simpa [build] using right
    | endOrBadStep v =>
      let y := x.line.successor.eval v
      have wy : y.length = x.line.successor.inputWidth := (x.line.successor.eval_length v).trans same
      have shape : v.length = x.line.successor.inputWidth ∧ v ≠ y ∧
          (x.line.successor.eval y = y ∨ x.value y ≤ x.value v) := by
        simp only [UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkWith, targetValid, Bool.true_and,
          Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq] at h
        exact ⟨h.1.1, h.1.2, h.2⟩
      by_cases links : x.line.predecessor.eval y = v
      · by_cases stops : x.line.successor.eval y = y
        · simp [recover, valid, y, links, stops, UniqueEndOfPotentialLine.IsSolution,
            UniqueEndOfPotentialLine.check, EndOfPotentialLine.check,
            EndOfLine.check, line, wy, show v ≠ x.line.successor.eval v from shape.2.1]
        · have drop := shape.2.2.resolve_left stops
          simp [recover, valid, y, links, stops, UniqueEndOfPotentialLine.IsSolution,
            UniqueEndOfPotentialLine.check, EndOfPotentialLine.check,
            EndOfPotentialLine.Instance.badPotential, shape.1, shape.2.1, drop]
      · simp [recover, valid, y, links, UniqueEndOfPotentialLine.IsSolution,
          UniqueEndOfPotentialLine.check, EndOfPotentialLine.check,
          EndOfLine.check, line, shape.1]

ptime_compile_compact [build, recover]
ptime_encoding recoveryEncoding : Instance × UniqueForwardEOPL.Answer

end TFNP.UniqueEndOfPotentialLineToUniqueForwardEOPL

namespace TFNP

open PTime.Encoding UniqueEndOfPotentialLineToUniqueForwardEOPL

set_option maxHeartbeats 1200000 in
def uniqueEndOfPotentialLineToUniqueForwardEOPLReduction :
    Reduction UniqueEndOfPotentialLine.problem (UniqueForwardEOPL.problem false) :=
  Reduction.ofCompiled build recover ⟨build_tm_certificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (EndOfPotentialLine.Instance.binaryEncoding.encode x ++
        (UniqueForwardEOPL.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
