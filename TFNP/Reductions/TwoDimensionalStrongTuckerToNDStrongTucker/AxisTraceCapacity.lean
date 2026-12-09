import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.AxisTraceProfile

/-! # Bound the coordinates and decorations stored by the trace fold -/

namespace TFNP.StrongTuckerFolding

open PTime PTime.SourceMeasurement PTime.Number PlanarPath

private def auxiliarySize : List Nat → Nat
  | [] => 1
  | head :: tail => 2 + natBits head + auxiliarySize tail

private def stepsSize : List FoldStep → Nat
  | [] => 1
  | step :: tail => 4 + natBits step.originalLast + natBits step.chunk + stepsSize tail

private theorem auxiliarySize_eq (coords : List Nat) :
    (runFoldedAxisTrace_graph.sourceFold.type5.value coords).size = auxiliarySize coords := by
  induction coords with
  | nil => rfl
  | cons coord rest ih =>
    change 1 + ((1 + natBits coord) + ((runFoldedAxisTrace_graph.sourceFold.type5.value rest).size + 0)) = _
    rw [ih, auxiliarySize]
    omega

private theorem stepsSize_eq (steps : List FoldStep) :
    (runFoldedAxisTrace_graph.sourceFold.type2.value steps).size = stepsSize steps := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨last, chunk⟩
    change 1 + ((1 + ((1 + natBits last) + ((1 + natBits chunk) + 0))) +
      ((runFoldedAxisTrace_graph.sourceFold.type2.value rest).size + 0)) =
        4 + natBits last + natBits chunk + stepsSize rest
    rw [ih]
    omega

private theorem decorationSize_eq (decorations : List Decoration) :
    (runFoldedAxisTrace_graph.sourceFold.type7.value decorations).size = 4 * decorations.length + 1 := by
  induction decorations with
  | nil => rfl
  | cons decoration rest ih =>
    rcases decoration with ⟨cap, direction⟩
    cases cap <;> cases direction <;>
      change 1 + (3 + ((runFoldedAxisTrace_graph.sourceFold.type7.value rest).size + 0)) = _
    all_goals rw [ih, List.length_cons]; omega

private theorem traceAccumulatorSize (state : AxisTraceState) :
    axisTraceFold.accumulatorSize state = 4 + natBits state.1 + auxiliarySize state.2.1 + 4 * state.2.2.length := by
  rcases state with ⟨coordinate, auxiliary, decorations⟩
  change 1 + ((1 + natBits coordinate) + (1 + ((runFoldedAxisTrace_graph.sourceFold.type5.value auxiliary).size +
    ((runFoldedAxisTrace_graph.sourceFold.type7.value decorations).size + 0)) + 0)) =
      4 + natBits coordinate + auxiliarySize auxiliary + 4 * decorations.length
  rw [auxiliarySize_eq, decorationSize_eq]
  omega

private theorem traceInputSize (state : axisTraceFold_state) :
    axisTraceFold.inputSize state = 4 + natBits state.1.1 + auxiliarySize state.1.2.1 + 4 * state.1.2.2.length + stepsSize state.2 := by
  change axisTraceFold.accumulatorSize state.1 + ((runFoldedAxisTrace_graph.sourceFold.type2.value state.2).size + 0) = _
  rw [traceAccumulatorSize, stepsSize_eq, Nat.add_zero]

private theorem stepsSize_length (steps : List FoldStep) : steps.length ≤ stepsSize steps := by
  induction steps with
  | nil => simp [stepsSize]
  | cons step tail ih => simp only [stepsSize, List.length_cons]; omega

private theorem stepWidth_le {step : FoldStep} {steps : List FoldStep} (present : step ∈ steps) :
    natBits step.originalLast ≤ stepsSize steps := by
  induction steps with
  | nil => simp at present
  | cons first tail ih =>
    simp only [stepsSize]
    rcases List.mem_cons.mp present with rfl | later
    · omega
    · have previous := ih later
      omega

private theorem recordAxisTrace_auxiliary_le (state : AxisTraceState) (step : FoldStep) :
    auxiliarySize (recordAxisTrace state step).2.1 ≤ auxiliarySize state.2.1 := by
  rcases state with ⟨point, added, before⟩
  cases added with
  | nil => exact Nat.le_refl _
  | cons head tail =>
    change auxiliarySize tail ≤ 2 + natBits head + auxiliarySize tail
    omega

private def axisTraceInvariant (original state : axisTraceFold_state) : Prop :=
  natBits state.1.1 ≤ axisTraceFold.inputSize original ∧
  auxiliarySize state.1.2.1 ≤ auxiliarySize original.1.2.1 ∧
  state.1.2.2.length + state.2.length ≤ original.1.2.2.length + original.2.length ∧
  ∀ step ∈ state.2, step ∈ original.2

theorem axisTraceCapacity : SourceFold.Budget axisTraceFold_fold axisTraceFold axisTraceInvariant ⟨8, 1⟩ where
  initial state := by
    have size := traceInputSize state
    exact ⟨by omega, le_rfl, le_rfl, fun _ mem => mem⟩
  preserves original state step tail good remaining := by
    change state.2 = step :: tail at remaining
    obtain ⟨_, aux, decorations, members⟩ := good
    have stepMember : step ∈ original.2 := members step (remaining ▸ List.mem_cons_self ..)
    have width : natBits (recordAxisTrace state.1 step).1 ≤ natBits step.originalLast :=
      BinaryNat.bitLength_mono (by simpa only [BinaryNat.toNat_ofNat] using (recordAxisTrace_bounds state.1 step).1)
    have size := traceInputSize original
    have stepSize := stepWidth_le stepMember
    change axisTraceInvariant original (recordAxisTrace state.1 step, tail)
    refine ⟨width.trans (by omega), (recordAxisTrace_auxiliary_le ..).trans aux, ?_, ?_⟩
    · change (recordAxisTrace state.1 step).2.2.length + tail.length ≤ _
      rw [(recordAxisTrace_bounds state.1 step).2.2]
      rw [remaining, List.length_cons] at decorations
      omega
    · exact fun later mem => members later (remaining ▸ List.mem_cons_of_mem _ mem)
  fits original state good := by
    obtain ⟨width, aux, decorations, _⟩ := good
    have steps := stepsSize_length original.2
    have inputSize := traceInputSize original
    change axisTraceFold.accumulatorSize state.1 ≤ 8 * (axisTraceFold.inputSize original + 1)^1
    rw [traceAccumulatorSize, pow_one]
    omega

ptime_source_fold_bound runAxisTrace using axisTraceCapacity

end TFNP.StrongTuckerFolding
