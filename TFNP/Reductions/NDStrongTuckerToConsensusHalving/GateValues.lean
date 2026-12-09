import TFNP.Reductions.NDStrongTuckerToConsensusHalving.NormalizedAgents
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.UnitValues

/-! # Signed gate values as sums of signed unit intervals -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

def Layout.scaleCuts (layout : Layout) (cuts : List Rational) : List Rat :=
  cuts.map fun point => point.toRat * layout.length

theorem Layout.scaledCuts_ordered {layout : Layout} {cuts : List Rational}
    (ordered : orderedCuts Rational.zero cuts = true) : (layout.scaleCuts cuts).Pairwise (· ≤ ·) := by
  have ⟨_, order⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  have ends := (List.pairwise_cons.mp order).2
  apply List.pairwise_map.mpr
  have sorted := ends.sublist (List.sublist_append_left cuts [Rational.one])
  exact sorted.imp fun le => mul_le_mul_of_nonneg_right le (by positivity)

theorem Layout.unitBlock_difference_scaled (layout : Layout) (position numerator denominator : Nat)
    (within : position < layout.length) (density : 0 < denominator) (cuts : List Rational)
    (ordered : orderedCuts Rational.zero cuts = true) :
    (difference [layout.unitBlock position numerator denominator] cuts).toRat =
      ((numerator : Rat) / denominator) * signedUnit position (layout.scaleCuts cuts) :=
  layout.unitBlock_difference position numerator denominator within density cuts ordered

theorem Layout.not_gate_difference {layout : Layout} {copy index : Nat} {input : GateInput} {cuts : List Rational}
    (copyFits : copy < layout.copies) (gateFits : index < layout.gates) (inputFits : input.Fits layout index)
    (ordered : orderedCuts Rational.zero cuts = true) :
    let start := layout.gatePosition copy index
    let values := layout.scaleCuts cuts
    (difference (layout.gateAgent copy index (.invert input)) cuts).toRat =
      (signedUnit start values + signedUnit (start + 2) values + signedUnit (layout.inputOf copy input) values) / 3 := by
  let start := layout.gatePosition copy index
  have bound := (layout.gatePosition_fits copyFits gateFits).2
  have fits0 : start < layout.length := by dsimp only [start]; omega
  have fits2 : start + 2 < layout.length := by dsimp only [start]; omega
  have ⟨den, order⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  have valid := (Bool.and_eq_true_iff.mp (layout.gateAgent_valid copyFits gateFits (gate := .invert input) inputFits)).1
  rw [difference_sum_blocks _ cuts valid den order]
  simp only [Layout.gateAgent, ← show start = layout.gatePosition copy index from rfl, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil,
    layout.unitBlock_difference_scaled start 1 3 fits0 (by decide) cuts ordered,
    layout.unitBlock_difference_scaled (start + 2) 1 3 fits2 (by decide) cuts ordered,
    layout.unitBlock_difference_scaled (layout.inputOf copy input) 1 3
      (layout.inputOf_lt copyFits gateFits inputFits) (by decide) cuts ordered]
  norm_num
  ring

theorem Layout.nand_gate_difference {layout : Layout} {copy index : Nat} {left right : GateInput} {cuts : List Rational}
    (copyFits : copy < layout.copies) (gateFits : index < layout.gates) (leftFits : left.Fits layout index)
    (rightFits : right.Fits layout index) (ordered : orderedCuts Rational.zero cuts = true) :
    let start := layout.gatePosition copy index
    let values := layout.scaleCuts cuts
    (difference (layout.gateAgent copy index (.nand left right)) cuts).toRat =
      (signedUnit start values + 2 * signedUnit (start + 2) values + signedUnit (layout.inputOf copy left) values +
        signedUnit (layout.inputOf copy right) values) / 5 := by
  let start := layout.gatePosition copy index
  have bound := (layout.gatePosition_fits copyFits gateFits).2
  have fits0 : start < layout.length := by dsimp only [start]; omega
  have fits2 : start + 2 < layout.length := by dsimp only [start]; omega
  have ⟨den, order⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  have valid := (Bool.and_eq_true_iff.mp (layout.gateAgent_valid copyFits gateFits (gate := .nand left right) ⟨leftFits, rightFits⟩)).1
  rw [difference_sum_blocks _ cuts valid den order]
  simp only [Layout.gateAgent, ← show start = layout.gatePosition copy index from rfl, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil,
    layout.unitBlock_difference_scaled start 1 5 fits0 (by decide) cuts ordered,
    layout.unitBlock_difference_scaled (start + 2) 2 5 fits2 (by decide) cuts ordered,
    layout.unitBlock_difference_scaled (layout.inputOf copy left) 1 5
      (layout.inputOf_lt copyFits gateFits leftFits) (by decide) cuts ordered,
    layout.unitBlock_difference_scaled (layout.inputOf copy right) 1 5
      (layout.inputOf_lt copyFits gateFits rightFits) (by decide) cuts ordered]
  norm_num
  ring

theorem Layout.feedback_difference {layout : Layout} {output : Nat} {cuts : List Rational}
    (positive : 0 < layout.copies) (outputFits : output < layout.gates)
    (ordered : orderedCuts Rational.zero cuts = true) :
    (difference (layout.feedbackAgent output) cuts).toRat =
      ((List.range layout.copies).map fun copy =>
        signedUnit (layout.gatePosition copy output + 1) (layout.scaleCuts cuts)).sum / layout.copies := by
  have valid := (Bool.and_eq_true_iff.mp (layout.feedbackAgent_valid positive outputFits)).1
  have ⟨den, order⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  rw [difference_sum_blocks _ cuts valid den order]
  simp only [Layout.feedbackAgent, List.map_map, Function.comp_def]
  let signed (copy : Nat) := signedUnit (layout.gatePosition copy output + 1) (layout.scaleCuts cuts)
  have values : (List.range layout.copies).map (fun copy =>
      (difference [layout.unitBlock (layout.gatePosition copy output + 1) 1 layout.copies] cuts).toRat) =
      (List.range layout.copies).map (fun copy => (1 / (layout.copies : Rat)) * signed copy) := by
    apply List.map_congr_left
    intro copy member
    have area := (layout.gatePosition_fits (List.mem_range.mp member) outputFits).2
    have inside : layout.gatePosition copy output + 1 < layout.length := by omega
    simpa [signed] using layout.unitBlock_difference_scaled (layout.gatePosition copy output + 1) 1
      layout.copies inside positive cuts ordered
  rw [values, List.sum_map_mul_left]
  dsimp only [signed]
  ring

theorem Layout.feedback_balance {layout : Layout} {output : Nat} {cuts : List Rational} {epsilon : Rational}
    (positive : 0 < layout.copies) (outputFits : output < layout.gates) (epsilonPos : 0 < epsilon.denominator)
    (ordered : orderedCuts Rational.zero cuts = true)
    (balance : balanced epsilon cuts (layout.feedbackAgent output) = true) :
    |((List.range layout.copies).map fun copy =>
      signedUnit (layout.gatePosition copy output + 1) (layout.scaleCuts cuts)).sum| ≤ layout.copies * epsilon.toRat := by
  have valid := (Bool.and_eq_true_iff.mp (layout.feedbackAgent_valid positive outputFits)).1
  have den := (orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered).1
  have bound := (balanced_iff_abs epsilonPos valid (fun p mem => den p (List.mem_append_left _ mem))).1 balance
  have scale : 0 < (layout.copies : Rat) := by exact_mod_cast positive
  rw [layout.feedback_difference positive outputFits ordered, abs_div, abs_of_nonneg scale.le, div_le_iff₀ scale] at bound
  simpa only [mul_comm epsilon.toRat] using bound

end TFNP.NDStrongTucker
