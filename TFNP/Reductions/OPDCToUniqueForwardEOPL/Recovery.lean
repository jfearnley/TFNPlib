import TFNP.Problems.UniqueForwardEOPL
import TFNP.Reductions.OPDCToUniqueForwardEOPL.WireLine

/-! # Recovering an OPDC answer from the two circuit evaluations -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding
open LocalOpt (unsigned)

def prepareRecovery (input : Instance × UniqueForwardEOPL.Answer) : Instance × Except Answer FrontierStep :=
  let (x, answer) := input
  (x, if x.valid then
      match answer with
      | .invalidInstance => .error .invalidInstance
      | .endOrBadStep v => endOutcome x (decodeVertex x v)
      | .overlappingPotentials v w => .error (recoverOverlap x (decodeVertex x v) (decodeVertex x w))
    else .error .invalidInstance)

def finishRecovery (input : Instance × Except Answer FrontierStep) : Answer := endAnswer input.1 input.2

def recover (input : Instance × UniqueForwardEOPL.Answer) : Answer := finishRecovery (prepareRecovery input)

theorem recover_correct_of_evaluation (x : Instance) (y : UniqueForwardEOPL.Instance)
    (width : y.successor.inputWidth = (vertexAxes x).length)
    (validMap : x.valid = true → y.valid = true)
    (succEval : x.valid = true → ∀ bits, bits.length = (vertexAxes x).length → y.successor.eval bits = wireNext x bits)
    (potentialEval : ∀ bits, bits.length = (vertexAxes x).length → y.value bits = unsigned (wirePotential x bits))
    (answer : UniqueForwardEOPL.Answer) (solved : UniqueForwardEOPL.IsSolution false y answer) :
    IsSolution x (recover (x, answer)) := by
  by_cases valid : x.valid = true
  · cases answer with
    | invalidInstance =>
      simp [UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkWith, validMap valid] at solved
    | endOrBadStep v =>
      simp only [UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkWith, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, bne_iff_ne, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at solved
      obtain ⟨⟨⟨_, fits⟩, active⟩, finish⟩ := solved
      have here := fits.trans width
      have there := wireNext_length valid here
      rw [succEval valid v here] at active finish
      rw [succEval valid _ there, potentialEval _ there, potentialEval _ here] at finish
      simpa only [recover, prepareRecovery, finishRecovery, recoverEnd, valid, ↓reduceIte] using
        wire_recover_end valid active.symm finish
    | overlappingPotentials v w =>
      simp only [UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkWith, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, bne_iff_ne, Bool.not_false, Bool.true_and, decide_eq_true_eq] at solved
      obtain ⟨⟨⟨⟨⟨⟨_, vFit⟩, wFit⟩, distinct⟩, vActive⟩, wActive⟩, overlap⟩ := solved
      have here := vFit.trans width
      have other := wFit.trans width
      have there := wireNext_length valid here
      rw [succEval valid v here] at vActive overlap
      rw [succEval valid w other] at wActive
      rw [potentialEval _ here, potentialEval _ other, potentialEval _ there] at overlap
      simpa only [recover, prepareRecovery, finishRecovery, endAnswer, valid, ↓reduceIte] using
        wire_recover_overlap valid vActive.symm wActive.symm distinct overlap
  · simp [recover, prepareRecovery, finishRecovery, endAnswer, IsSolution, check, Bool.eq_false_iff.mpr valid]

end TFNP.OPDC.SliceWalk
