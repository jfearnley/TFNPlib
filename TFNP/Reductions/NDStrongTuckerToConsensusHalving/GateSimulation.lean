import TFNP.Reductions.NDStrongTuckerToConsensusHalving.GateValues

/-! # Simulating NAND and NOT with one gate cut -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

private theorem oneCut_cell {layout : Layout} {cuts : List Rational} {start offset : Nat}
    (fits : offset < 3) {before after : List Rat} {cut : Rat}
    (places : layout.scaleCuts cuts = before ++ cut :: after)
    (lower : ∀ p ∈ before, p ≤ start) (upper : ∀ p ∈ after, (start : Rat) + 3 ≤ p) :
    signedUnit (start + offset) (layout.scaleCuts cuts) =
      signValue (before.length % 2 == 0) * unitDifference offset (cut - start) := by
  rw [places, signedUnit_oneCut]
  · unfold unitDifference
    rw [show cut - ((start + offset : Nat) : Rat) = cut - start - offset by push_cast; ring]
  · intro p member
    have lo := lower p member
    push_cast
    linarith
  · intro p member
    have hi := upper p member
    have fit : (offset : Rat) ≤ 2 := by exact_mod_cast (show offset ≤ 2 by omega)
    push_cast
    linarith

private theorem abs_sign_mul (sign : Bool) (value : Rat) : |signValue sign * value| = |value| := by
  cases sign <;> simp [signValue]

theorem Layout.not_gate_simulates {layout : Layout} {copy index : Nat} {input : GateInput} {cuts : List Rational}
    {epsilon : Rational} (copyFits : copy < layout.copies) (gateFits : index < layout.gates)
    (inputFits : input.Fits layout index) (epsilonPos : 0 < epsilon.denominator) (small : epsilon.toRat < 1 / 3)
    (ordered : orderedCuts Rational.zero cuts = true)
    (balance : balanced epsilon cuts (layout.gateAgent copy index (.invert input)) = true)
    {before after : List Rat} {cut : Rat} (places : layout.scaleCuts cuts = before ++ cut :: after)
    (lower : ∀ p ∈ before, p ≤ layout.gatePosition copy index)
    (upper : ∀ p ∈ after, (layout.gatePosition copy index : Rat) + 3 ≤ p) (arg : Bool)
    (inputValue : signedUnit (layout.inputOf copy input) (layout.scaleCuts cuts) =
      signValue (before.length % 2 == 0) * signValue arg) :
    signedUnit (layout.gatePosition copy index + 1) (layout.scaleCuts cuts) =
      signValue (before.length % 2 == 0) * signValue (!arg) := by
  let start := layout.gatePosition copy index
  let sign := before.length % 2 == 0
  let t := cut - (start : Rat)
  have valid := (Bool.and_eq_true_iff.mp (layout.gateAgent_valid copyFits gateFits (gate := .invert input) inputFits)).1
  have den := (orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered).1
  have balanced := (balanced_iff_abs epsilonPos valid (fun p mem => den p (List.mem_append_left _ mem))).1 balance
  have left : signedUnit start (layout.scaleCuts cuts) = signValue sign * unitDifference 0 t := by
    simpa only [Nat.add_zero, Nat.cast_zero] using oneCut_cell (offset := 0) (by decide) places lower upper
  have right : signedUnit (start + 2) (layout.scaleCuts cuts) = signValue sign * unitDifference 2 t :=
    oneCut_cell (offset := 2) (by decide) places lower upper
  have law := layout.not_gate_difference copyFits gateFits inputFits ordered
  dsimp only at law
  rw [← show start = layout.gatePosition copy index from rfl, left, right, inputValue] at law
  have value : (difference (layout.gateAgent copy index (.invert input)) cuts).toRat =
      signValue sign * ((unitDifference 0 t + unitDifference 2 t + signValue arg) / 3) := law.trans (by ring)
  rw [value, abs_sign_mul, abs_div, abs_of_nonneg (by norm_num : (0 : Rat) ≤ 3),
    div_le_iff₀ (by norm_num : (0 : Rat) < 3)] at balanced
  have center := oneCut_cell (offset := 1) (by decide) places lower upper
  change _ = signValue sign * signValue (!arg)
  have one : ((1 : Nat) : Rat) = 1 := by norm_num
  change _ = signValue sign * unitDifference ((1 : Nat) : Rat) t at center
  rw [one, not_of_oneCut small arg (by simpa only [mul_comm epsilon.toRat] using balanced)] at center
  exact center

theorem Layout.nand_gate_simulates {layout : Layout} {copy index : Nat} {left right : GateInput} {cuts : List Rational}
    {epsilon : Rational} (copyFits : copy < layout.copies) (gateFits : index < layout.gates)
    (leftFits : left.Fits layout index) (rightFits : right.Fits layout index)
    (epsilonPos : 0 < epsilon.denominator) (small : epsilon.toRat < 1 / 5) (ordered : orderedCuts Rational.zero cuts = true)
    (balance : balanced epsilon cuts (layout.gateAgent copy index (.nand left right)) = true)
    {before after : List Rat} {cut : Rat} (places : layout.scaleCuts cuts = before ++ cut :: after)
    (lower : ∀ p ∈ before, p ≤ layout.gatePosition copy index)
    (upper : ∀ p ∈ after, (layout.gatePosition copy index : Rat) + 3 ≤ p) (a b : Bool)
    (leftValue : signedUnit (layout.inputOf copy left) (layout.scaleCuts cuts) = signValue (before.length % 2 == 0) * signValue a)
    (rightValue : signedUnit (layout.inputOf copy right) (layout.scaleCuts cuts) = signValue (before.length % 2 == 0) * signValue b) :
    signedUnit (layout.gatePosition copy index + 1) (layout.scaleCuts cuts) =
      signValue (before.length % 2 == 0) * signValue (!(a && b)) := by
  let start := layout.gatePosition copy index
  let sign := before.length % 2 == 0
  let t := cut - (start : Rat)
  have valid := (Bool.and_eq_true_iff.mp (layout.gateAgent_valid copyFits gateFits (gate := .nand left right) ⟨leftFits, rightFits⟩)).1
  have den := (orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered).1
  have balanced := (balanced_iff_abs epsilonPos valid (fun p mem => den p (List.mem_append_left _ mem))).1 balance
  have leftCell : signedUnit start (layout.scaleCuts cuts) = signValue sign * unitDifference 0 t := by
    simpa only [Nat.add_zero, Nat.cast_zero] using oneCut_cell (offset := 0) (by decide) places lower upper
  have rightCell : signedUnit (start + 2) (layout.scaleCuts cuts) = signValue sign * unitDifference 2 t :=
    oneCut_cell (offset := 2) (by decide) places lower upper
  have law := layout.nand_gate_difference copyFits gateFits leftFits rightFits ordered
  dsimp only at law
  rw [← show start = layout.gatePosition copy index from rfl, leftCell, rightCell, leftValue, rightValue] at law
  have value : (difference (layout.gateAgent copy index (.nand left right)) cuts).toRat =
      signValue sign * ((unitDifference 0 t + 2 * unitDifference 2 t + signValue a + signValue b) / 5) := law.trans (by ring)
  rw [value, abs_sign_mul, abs_div, abs_of_nonneg (by norm_num : (0 : Rat) ≤ 5),
    div_le_iff₀ (by norm_num : (0 : Rat) < 5)] at balanced
  have center := oneCut_cell (offset := 1) (by decide) places lower upper
  change _ = signValue sign * signValue (!(a && b))
  have one : ((1 : Nat) : Rat) = 1 := by norm_num
  change _ = signValue sign * unitDifference ((1 : Nat) : Rat) t at center
  rw [one, nand_of_oneCut small a b (by simpa only [mul_comm epsilon.toRat] using balanced)] at center
  exact center

end TFNP.NDStrongTucker
