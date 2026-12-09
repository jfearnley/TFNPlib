import TFNP.Reductions.OPDCToUniqueForwardEOPL.ResumeFlags

/-! # Bound the saved completion flags during the OPDC resume scan -/

namespace TFNP.OPDC.SliceWalk

open PTime

private theorem flagsSize (flags : Bits) : resumeFlagFold.accumulatorSize flags = 2 * flags.length + 1 := by
  induction flags with
  | nil => rfl
  | cons head tail ih =>
    cases head <;>
      change 1 + (1 + (resumeFlagFold.accumulatorSize tail + 0)) = 2 * (tail.length + 1) + 1
    all_goals rw [ih]; omega

private def framesSize (frames : List QueryFrame) : Nat :=
  (collectOPDCResumeFlags_graph.sourceFold.type8.value frames).size

private theorem framesSize_length (frames : List QueryFrame) : frames.length ≤ framesSize frames := by
  induction frames with
  | nil => exact Nat.zero_le _
  | cons frame tail ih =>
    change tail.length + 1 ≤ 1 + ((collectOPDCResumeFlags_graph.sourceFold.type9.value frame).size +
      (framesSize tail + 0))
    omega

private def flagInvariant (original state : resumeFlagFold_state) : Prop :=
  state.2.2.1.length + state.2.2.2.length ≤ resumeFlagFold.inputSize original

theorem resumeFlagCapacity :
    SourceFold.Budget resumeFlagFold_fold resumeFlagFold flagInvariant ⟨2, 1⟩ where
  initial input := by
    have flags := flagsSize input.2.2.1
    have frames := framesSize_length input.2.2.2
    change _ ≤ (collectOPDCResumeFlags_graph.sourceFold.type1.value input.1).size +
      ((collectOPDCResumeFlags_graph.sourceFold.type2.value input.2.1).size +
        (resumeFlagFold.accumulatorSize input.2.2.1 + (framesSize input.2.2.2 + 0)))
    omega
  preserves original state frame tail invariant remaining := by
    change state.2.2.2 = frame :: tail at remaining
    change state.2.2.1.length + state.2.2.2.length ≤ resumeFlagFold.inputSize original at invariant
    change (recordResumeFlag state.1 state.2.1 state.2.2.1 frame).length + tail.length ≤ _
    rw [remaining, List.length_cons] at invariant
    simp only [recordResumeFlag, List.length_cons]
    omega
  fits original state invariant := by
    change state.2.2.1.length + state.2.2.2.length ≤ resumeFlagFold.inputSize original at invariant
    change resumeFlagFold.accumulatorSize state.2.2.1 ≤ 2 * (resumeFlagFold.inputSize original + 1)^1
    rw [flagsSize, Nat.pow_one]
    omega

ptime_source_fold_bound collectResumeFlags using resumeFlagCapacity

end TFNP.OPDC.SliceWalk
