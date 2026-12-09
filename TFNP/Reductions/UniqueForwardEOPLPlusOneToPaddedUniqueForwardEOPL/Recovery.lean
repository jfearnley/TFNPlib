import TFNP.Reductions.UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.Wires

/-! # Recovering a source solution from a padded line -/

namespace TFNP.ForwardLinePadding

open UniqueForwardEOPL (Instance)
open LocalOpt (unsigned)

def recover : Instance × PaddedUniqueForwardEOPL.Answer → UniqueForwardEOPL.Answer
  | (x, .lastOrBadStep v) =>
    if x.valid then .endOrBadStep (decodeVertex x v).owner else .invalidInstance
  | (x, .duplicate v w) =>
    if x.valid then recoverDuplicate (decodeVertex x v) (decodeVertex x w) else .invalidInstance
  | (_, .invalidInstance) => .invalidInstance

theorem recover_correct_of_evaluation (x : Instance) (y : PaddedUniqueForwardEOPL.Instance)
    (validMap : x.valid = true → y.valid = true) (width : y.successor.inputWidth = (vertexAxes x).length)
    (next : ∀ v, v.length = (vertexAxes x).length → y.successor.eval v = wireNext x v)
    (value : ∀ v, v.length = (vertexAxes x).length → y.value v = unsigned (wireValue x v))
    (live : ∀ v, v.length = (vertexAxes x).length → y.active v = wireActive x v)
    (last : y.lastValue = lastValue x)
    (answer : PaddedUniqueForwardEOPL.Answer) (solution : PaddedUniqueForwardEOPL.IsSolution y answer) :
    UniqueForwardEOPL.IsSolution true x (recover (x, answer)) := by
  by_cases valid : x.valid = true
  · cases answer with
    | invalidInstance => simp [PaddedUniqueForwardEOPL.IsSolution, PaddedUniqueForwardEOPL.check, validMap valid] at solution
    | lastOrBadStep v =>
      simp only [PaddedUniqueForwardEOPL.IsSolution, PaddedUniqueForwardEOPL.check, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at solution
      obtain ⟨⟨⟨_, len⟩, activeV⟩, stop⟩ := solution
      have vWidth := len.trans width
      rw [live v vWidth] at activeV
      have bound : (decodeVertex x v).value x ≤ lastValue x :=
        active_value_le_last (Bool.and_eq_true_iff.mp activeV).2
      have atLast : (decodeVertex x v).value x = lastValue x := by
        by_contra notLast
        have below : unsigned (wireValue x v) < lastValue x := by
          rw [wireValue_value activeV]
          omega
        have good := wireNext_follows activeV below
        have widthNext := wireNext_length x v vWidth
        have follows : y.follows v = true := by
          simp only [PaddedUniqueForwardEOPL.Instance.follows, next v vWidth, live _ widthNext, good.1, Bool.true_and,
            value _ widthNext, value _ vWidth, good.2, beq_self_eq_true]
        rw [follows, Bool.true_eq_false, or_false, last, value _ vWidth, wireValue_value activeV] at stop
        exact notLast stop
      simpa only [recover, valid, ↓reduceIte] using last_recovers (Bool.and_eq_true_iff.mp activeV).2 atLast
    | duplicate v w =>
      simp only [PaddedUniqueForwardEOPL.IsSolution, PaddedUniqueForwardEOPL.check, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne] at solution
      obtain ⟨⟨⟨⟨⟨⟨_, vLength⟩, wLength⟩, liveV⟩, liveW⟩, distinct⟩, equal⟩ := solution
      have vWidth := vLength.trans width
      have wWidth := wLength.trans width
      rw [live v vWidth] at liveV
      rw [live w wWidth] at liveW
      rw [value v vWidth, value w wWidth, wireValue_value liveV, wireValue_value liveW] at equal
      have unique : decodeVertex x v ≠ decodeVertex x w := by
        intro same
        have vCode : encodeVertex x (decodeVertex x v) = v := by
          exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp liveV).1).2
        have wCode : encodeVertex x (decodeVertex x w) = w := by
          exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp liveW).1).2
        exact distinct (vCode.symm.trans ((congrArg (encodeVertex x) same).trans wCode))
      simpa only [recover, valid, ↓reduceIte] using
        duplicate_recovers (Bool.and_eq_true_iff.mp liveV).2 (Bool.and_eq_true_iff.mp liveW).2 unique equal
  · cases answer <;> simp [recover, valid, UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkWith]

end TFNP.ForwardLinePadding
