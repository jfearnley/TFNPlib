import TFNP.Reductions.EndOfLineToStrongSperner.FoldReplay

/-! # Bound the auxiliary signs and labels accumulated by cap replay -/

namespace TFNP.PlanarPath

open PTime PTime.Encoding

private def signsSize (xs : Bits) : Nat :=
  (replayFoldMarks_graph.sourceFold.type1.value xs).size

private def marksSize (xs : List FoldMark) : Nat :=
  (replayFoldMarks_graph.sourceFold.type4.value xs).size

private theorem signsSize_eq (xs : Bits) : signsSize xs = 2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change 1 + (1 + (signsSize rest + 0)) = 2*(rest.length+1)+1
    omega

private theorem marksSize_bounds (xs : List FoldMark) : xs.length ≤ marksSize xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    change rest.length+1 ≤ 1 + ((replayFoldMarks_graph.sourceFold.type5.value a).size + (marksSize rest+0))
    omega

private theorem replayAccumulatorSize (older signs : Bits) :
    replayModel.accumulatorSize (older,signs) = 2*older.length+2*signs.length+3 := by
  change 1 + (signsSize older + (signsSize signs+0)) = _
  rw [signsSize_eq,signsSize_eq]
  omega

private def inputLengths (state : replayModel_state) : Nat :=
  state.1.length + state.2.1.length + state.2.2.1.1.length + state.2.2.1.2.length + state.2.2.2.length

private theorem inputLengths_le (input : replayModel_state) : inputLengths input ≤ replayModel.inputSize input := by
  rcases input with ⟨before,after,⟨older,signs⟩,marks⟩
  change before.length + after.length + older.length + signs.length + marks.length ≤
    signsSize before + (signsSize after + (replayModel.accumulatorSize (older,signs) + (marksSize marks+0)))
  have marksBound := marksSize_bounds marks
  rw [signsSize_eq,signsSize_eq,replayAccumulatorSize]
  omega

private def replayInvariant (original state : replayModel_state) : Prop :=
  state.1 = original.1 ∧ state.2.1 = original.2.1 ∧
  state.2.2.1.1.length + state.2.2.2.length ≤ inputLengths original ∧
  state.2.2.1.2.length + state.2.2.2.length ≤ 2*inputLengths original+2

theorem replayBudget : SourceFold.Budget replayModel_fold replayModel replayInvariant ⟨8,1⟩ where
  initial input := by
    unfold replayInvariant inputLengths
    exact ⟨rfl,rfl,by omega,by omega⟩
  preserves original state mark tail inv eq := by
    rcases state with ⟨before,after,⟨older,signs⟩,old⟩
    change old = mark::tail at eq
    subst old
    obtain ⟨sameBefore,sameAfter,olderBound,signsBound⟩ := inv
    have sides : before.length+after.length ≤ inputLengths original := by
      change before = original.1 at sameBefore
      change after = original.2.1 at sameAfter
      rw [sameBefore,sameAfter]
      unfold inputLengths
      omega
    change replayInvariant original (before,after,replayFoldStep before after (older,signs) mark,tail)
    change older.length+(mark::tail).length ≤ inputLengths original at olderBound
    change signs.length+(mark::tail).length ≤ 2*inputLengths original+2 at signsBound
    refine ⟨sameBefore,sameAfter,?_,?_⟩
    · change (mark.auxiliaryAtZero::older).length+tail.length ≤ inputLengths original
      simp only [List.length_cons] at olderBound ⊢
      omega
    · change (mark.direction::(if mark.capped then older ++ before ++ [mark.coordinate == 0] ++ after else signs)).length +
        tail.length ≤ 2*inputLengths original+2
      cases mark.capped <;> simp only [Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_append,List.length_nil]
      all_goals simp only [List.length_cons] at olderBound signsBound; omega
  fits original state inv := by
    obtain ⟨_,_,olderBound,signsBound⟩ := inv
    have lengthBound := inputLengths_le original
    change replayModel.accumulatorSize state.2.2.1 ≤ 8 * (replayModel.inputSize original+1)^1
    have width : replayModel.accumulatorSize state.2.2.1 =
        2*state.2.2.1.1.length+2*state.2.2.1.2.length+3 := replayAccumulatorSize _ _
    rw [width,pow_one]
    omega

ptime_source_fold_bound replayFoldMarks using replayBudget

end TFNP.PlanarPath
