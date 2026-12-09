import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.RecoveryPointFold

/-! # Bound the accumulated point encodings during answer recovery -/

namespace TFNP.StrongTuckerFolding

open PTime

private theorem bitsSize (bits : Bits) :
    (scanPlannedRecoveryPoints_graph.sourceFold.type7.value bits).size = 2 * bits.length + 1 := by
  induction bits with
  | nil => rfl
  | cons head tail ih =>
    cases head <;>
      change 1 + (1 + ((scanPlannedRecoveryPoints_graph.sourceFold.type7.value tail).size + 0)) = 2 * (tail.length + 1) + 1
    all_goals rw [ih]; omega

private noncomputable def pointsSize (points : List Bits) : Nat :=
  (scanPlannedRecoveryPoints_graph.sourceFold.type6.value points).size

private theorem pointsSize_cons (point : Bits) (tail : List Bits) :
    pointsSize (point :: tail) = 2 * point.length + 2 + pointsSize tail := by
  change 1 + ((scanPlannedRecoveryPoints_graph.sourceFold.type7.value point).size + (pointsSize tail + 0)) = _
  rw [bitsSize]
  omega

private theorem pointsSize_length (points : List Bits) : points.length ≤ pointsSize points := by
  induction points with
  | nil => exact Nat.zero_le _
  | cons head tail ih => rw [List.length_cons, pointsSize_cons]; omega

private theorem pointsSize_mem {point : Bits} {points : List Bits} (member : point ∈ points) :
    point.length ≤ pointsSize points := by
  induction points with
  | nil => simp at member
  | cons head tail ih =>
    rw [pointsSize_cons]
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · have h := ih later
      omega

private theorem pointsSize_bound (points : List Bits) (width : Nat) (fits : ∀ p ∈ points, p.length ≤ width) :
    pointsSize points ≤ 1 + (2 * width + 2) * points.length := by
  induction points with
  | nil => exact le_rfl
  | cons head tail ih =>
    have bound := fits head List.mem_cons_self
    have rest := ih (fun point member => fits point (List.mem_cons_of_mem _ member))
    rw [pointsSize_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem ticksSize (ticks : List Unit) : ticks.length ≤ (scanPlannedRecoveryPoints_graph.sourceFold.type5.value ticks).size := by
  induction ticks with
  | nil => exact Nat.zero_le _
  | cons head tail ih =>
    cases head
    change tail.length + 1 ≤ 1 + (1 + ((scanPlannedRecoveryPoints_graph.sourceFold.type5.value tail).size + 0))
    omega

private theorem recoveryPointFold_input (input : recoveryPointFold_state) :
    input.2.1.length + pointsSize input.2.2.1 + pointsSize input.2.2.2 ≤ recoveryPointFold.inputSize input := by
  have ticks := ticksSize input.2.1
  change _ ≤ (scanPlannedRecoveryPoints_graph.sourceFold.type1.value input.1).size +
    ((scanPlannedRecoveryPoints_graph.sourceFold.type5.value input.2.1).size +
      (pointsSize input.2.2.1 + (pointsSize input.2.2.2 + 0)))
  omega

private def recoveryPointInvariant (original state : recoveryPointFold_state) : Prop :=
  state.2.1 = original.2.1 ∧
    state.2.2.1.length + state.2.2.2.length ≤ recoveryPointFold.inputSize original ∧
    ∀ point ∈ state.2.2.1, point.length ≤ 2 * recoveryPointFold.inputSize original

theorem recoveryPointCapacity :
    SourceFold.Budget recoveryPointFold_fold recoveryPointFold recoveryPointInvariant ⟨8, 2⟩ where
  initial input := by
    have size := recoveryPointFold_input input
    have acc := pointsSize_length input.2.2.1
    have remaining := pointsSize_length input.2.2.2
    refine ⟨rfl, by omega, fun p mem => ?_⟩
    have point := pointsSize_mem mem
    omega
  preserves original state point tail invariant remaining := by
    change state.2.2.2 = point :: tail at remaining
    obtain ⟨ticks, count, widths⟩ := invariant
    have size := recoveryPointFold_input original
    let next := decodePlannedPoint state.1 state.2.1 point
    change recoveryPointInvariant original (state.1, state.2.1, next :: state.2.2.1, tail)
    refine ⟨ticks, ?_, ?_⟩
    · change (next :: state.2.2.1).length + tail.length ≤ recoveryPointFold.inputSize original
      rw [remaining, List.length_cons] at count
      simp only [List.length_cons]
      omega
    · intro p mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · rw [show next.length = 2 * state.2.1.length from decodePlannedPoint_length .., ticks]
        omega
      · exact widths p earlier
  fits original state invariant := by
    obtain ⟨_, count, widths⟩ := invariant
    let budget := recoveryPointFold.inputSize original
    have length : state.2.2.1.length ≤ budget := by dsimp [budget]; omega
    have size := (pointsSize_bound _ _ widths).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ length) 1)
    change pointsSize state.2.2.1 ≤ 8 * (budget + 1)^2
    exact size.trans (by
      change 1 + (2 * (2 * budget) + 2) * budget ≤ _
      nlinarith [Nat.zero_le budget, Nat.zero_le (budget * budget)])

ptime_source_fold_bound scanPlannedPoints using recoveryPointCapacity

end TFNP.StrongTuckerFolding
