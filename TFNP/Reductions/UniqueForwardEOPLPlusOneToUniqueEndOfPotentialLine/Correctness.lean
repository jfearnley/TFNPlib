import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.Answer

/-! # Correctness of the pebbling reduction from circuit evaluation -/

namespace TFNP.ForwardLinePebbling

open PTime.Encoding UniqueForwardEOPL

theorem recover_correct_of_evaluation (x : Instance) (y : EndOfPotentialLine.Instance)
    (width : y.line.successor.inputWidth = (vertexAxes x).length)
    (start : y.line.zero = zeroWires x)
    (validMap : x.valid = true → y.valid = true)
    (succEval : ∀ bits, bits.length = (vertexAxes x).length → y.line.successor.eval bits = wireStep (x, false, bits))
    (predEval : ∀ bits, bits.length = (vertexAxes x).length → y.line.predecessor.eval bits = wireStep (x, true, bits))
    (potential : ∀ bits, bits.length = (vertexAxes x).length → y.value bits = LocalOpt.unsigned (wireRank (x, bits)))
    (answer : UniqueEndOfPotentialLine.Answer) (solved : UniqueEndOfPotentialLine.IsSolution y answer) :
    IsSolution true x (recover (x, answer)) := by
  by_cases valid : x.valid = true
  · cases answer with
    | inherited inherited => cases inherited with
      | invalidInstance =>
        change (!y.valid) = true at solved
        simp [validMap valid] at solved
      | line v =>
        simp only [UniqueEndOfPotentialLine.IsSolution, UniqueEndOfPotentialLine.check, EndOfPotentialLine.check,
          EndOfLine.check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at solved
        have fits := solved.2.1.2.trans width
        have bad := solved.2.2
        rw [succEval _ fits, predEval _ fits] at bad
        rw [predEval _ (wireStep_length x false v fits), succEval _ (wireStep_length x true v fits), start] at bad
        exact wireLine_answer valid v bad
      | potential v =>
        simp only [UniqueEndOfPotentialLine.IsSolution, UniqueEndOfPotentialLine.check, EndOfPotentialLine.check,
          EndOfPotentialLine.Instance.badPotential, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
          beq_eq_false_iff_ne, decide_eq_true_eq] at solved
        have fits := solved.1.2.trans width
        have active := solved.2.1.1
        rw [succEval _ fits] at active
        have increment := wireRank_increments valid active.symm
        have bad := solved.2.2
        rw [succEval _ fits, potential _ (wireStep_length x false v fits), potential _ fits] at bad
        omega
    | overlappingPotentials u v =>
      simp only [UniqueEndOfPotentialLine.IsSolution, UniqueEndOfPotentialLine.check, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq] at solved
      obtain ⟨⟨⟨⟨⟨⟨_, fitU⟩, fitV⟩, distinct⟩, activeU⟩, activeV⟩, overlap⟩ := solved
      have uWidth := fitU.trans width
      have vWidth := fitV.trans width
      rw [succEval _ uWidth] at activeU
      rw [succEval _ vWidth] at activeV
      rw [potential _ uWidth, potential _ vWidth, succEval _ uWidth,
        potential _ (wireStep_length x false u uWidth)] at overlap
      exact wireOverlap_answer valid activeU.symm activeV.symm distinct overlap
  · simp [recover, IsSolution, checkWith, Bool.eq_false_iff.mpr valid]

end TFNP.ForwardLinePebbling
