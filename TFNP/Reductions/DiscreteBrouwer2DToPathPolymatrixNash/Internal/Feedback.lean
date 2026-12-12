import TFNP.Data.RationalArithmetic
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

/-! # Following return wires identifies the inputs with the final outputs -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal

open RegisterProgram

def feedbackRegister (level length bit : Nat) : Nat :=
  if level == 0 || level == length then bit else 8 + bit

theorem return_eq (value : Nat → Nat → Rat) (length bit : Nat)
    (copied : ∀ j < length,
      value j (feedbackRegister j length bit) =
        value (j+1) (feedbackRegister (j+1) length bit)) :
    value 0 bit = value length bit := by
  have invariant (j : Nat) (hj : j ≤ length) :
      value 0 (feedbackRegister 0 length bit) = value j (feedbackRegister j length bit) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (copied j (by omega))
  simpa [feedbackRegister] using invariant length le_rfl

theorem resetScratch_correct (s : State) (bounds : InUnit s) :
    run BrouwerProgram.resetScratch s = initial (s 0) (s 1) := by
  funext i
  by_cases inside : i < 8
  · interval_cases i
    · simpa [BrouwerProgram.resetScratch, run, initial, Step.run, Step.gateAt, Gate.eval,
        clip_clip] using clip_eq_of_inUnit (bounds 0).1 (bounds 0).2
    · simpa [BrouwerProgram.resetScratch, run, initial, Step.run, Step.gateAt, Gate.eval,
        clip_clip] using clip_eq_of_inUnit (bounds 1).1 (bounds 1).2
    all_goals norm_num [BrouwerProgram.resetScratch, run, initial, Step.run, Step.gateAt, Gate.eval, clip]
  · have n0 : i ≠ 0 := by omega
    have n1 : i ≠ 1 := by omega
    rw [initial, ite_eq_right n0, ite_eq_right n1]
    change Step.run _ _ i = 0
    simp only [Step.run, inside, ↓reduceIte]

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal
