import TFNP.Reductions.NDStrongTuckerToConsensusHalving.GateValues

/-! # The gate and auxiliary agents each force an interior cut -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

private theorem signedUnit_onGap (position : Nat) {left right : Rat} {before after : List Rat}
    (lower : left ≤ position) (upper : (position : Rat) + 1 ≤ right)
    (beforeBounds : ∀ p ∈ before, p ≤ left) (afterBounds : ∀ p ∈ after, right ≤ p) :
    signedUnit position (before ++ after) = signValue (before.length % 2 == 0) :=
  signedUnit_noCut position before after (fun p mem => (beforeBounds p mem).trans lower)
    (fun p mem => upper.trans (afterBounds p mem))

theorem Layout.auxiliary_forces_cut {layout : Layout} {copy index : Nat} {cuts : List Rational} {epsilon : Rational}
    (copyFits : copy < layout.copies) (gateFits : index < layout.gates) (epsilonPos : 0 < epsilon.denominator)
    (small : epsilon.toRat < 1) (ordered : orderedCuts Rational.zero cuts = true)
    (balancedAux : balanced epsilon cuts (layout.auxiliaryAgent copy index) = true) :
    ∃ t ∈ layout.scaleCuts cuts, (layout.gatePosition copy index : Rat) + 3 < t ∧
      t < (layout.gatePosition copy index : Rat) + 4 := by
  let position := layout.gatePosition copy index + 3
  have top := (layout.gatePosition_fits copyFits gateFits).2
  have inside : position < layout.length := by dsimp only [position]; omega
  have ⟨den, _⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  have valid := (Bool.and_eq_true_iff.mp (layout.auxiliaryAgent_valid copyFits gateFits)).1
  have balance := (balanced_iff_abs epsilonPos valid (fun p mem => den p (List.mem_append_left _ mem))).1 balancedAux
  change |(difference [layout.unitBlock position 1 1] cuts).toRat| ≤ epsilon.toRat at balance
  rw [layout.unitBlock_difference_scaled position 1 1 inside (by decide) cuts ordered] at balance
  by_contra failure
  push Not at failure
  have gap (t : Rat) (mem : t ∈ layout.scaleCuts cuts) : ¬ ((position : Rat) < t ∧ t < position + 1) := by
    have bad := failure t mem
    dsimp [position]
    push_cast
    intro h
    exact (not_lt_of_ge (bad h.1)) (by linarith [h.2])
  obtain ⟨before, after, eq, lower, upper⟩ := splitCutsAtGap (layout.scaleCuts cuts) position (position + 1)
    (Layout.scaledCuts_ordered ordered) gap
  rw [eq, signedUnit_noCut position before after lower upper] at balance
  have unit (b : Bool) : |signValue b| = 1 := by cases b <;> norm_num [signValue]
  change |((1 : Rat) / 1) * signValue (before.length % 2 == 0)| ≤ epsilon.toRat at balance
  rw [div_one, one_mul, unit] at balance
  exact (not_lt_of_ge balance) small

theorem Layout.gate_forces_cut {layout : Layout} {copy index : Nat} {gate : SimulatedGate}
    {cuts : List Rational} {epsilon : Rational}
    (copyFits : copy < layout.copies) (gateFits : index < layout.gates) (inputs : gate.Fits layout index)
    (epsilonPos : 0 < epsilon.denominator) (small : epsilon.toRat < 1 / 5)
    (ordered : orderedCuts Rational.zero cuts = true)
    (gateBalance : balanced epsilon cuts (layout.gateAgent copy index gate) = true) :
    ∃ t ∈ layout.scaleCuts cuts, (layout.gatePosition copy index : Rat) < t ∧
      t < (layout.gatePosition copy index : Rat) + 3 := by
  let start := layout.gatePosition copy index
  have ⟨den, _⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  have valid := (Bool.and_eq_true_iff.mp (layout.gateAgent_valid copyFits gateFits inputs)).1
  have balance := (balanced_iff_abs epsilonPos valid (fun p mem => den p (List.mem_append_left _ mem))).1 gateBalance
  have sorted := Layout.scaledCuts_ordered (layout := layout) ordered
  by_contra failure
  have gap : ∀ t ∈ layout.scaleCuts cuts, ¬ ((start : Rat) < t ∧ t < start + 3) :=
    fun t mem h => failure ⟨t, mem, h⟩
  obtain ⟨before, after, eq, lower, upper⟩ := splitCutsAtGap _ start (start + 3) sorted gap
  let sign := before.length % 2 == 0
  have first : signedUnit start (layout.scaleCuts cuts) = signValue sign := by
    rw [eq]
    exact signedUnit_onGap start (le_refl _) (by linarith) lower upper
  have third : signedUnit (start + 2) (layout.scaleCuts cuts) = signValue sign := by
    rw [eq]
    apply signedUnit_onGap (start + 2) (left := start) (right := (start : Rat) + 3) _ _ lower upper
    · exact_mod_cast (Nat.le_add_right start 2)
    · push_cast
      linarith
  cases gate with
  | invert arg =>
    let value := signedUnit (layout.inputOf copy arg) (layout.scaleCuts cuts)
    have range := signedUnit_bounds (layout.inputOf copy arg) _ sorted
    have delta := layout.not_gate_difference copyFits gateFits inputs ordered
    have combined : (difference (layout.gateAgent copy index (.invert arg)) cuts).toRat =
        (2 * signValue sign + value) / 3 := by
      dsimp only at delta
      rw [← show start = layout.gatePosition copy index from rfl, first, third] at delta
      rw [delta]
      dsimp only [value]
      ring
    rw [combined, abs_div, abs_of_nonneg (by norm_num : (0 : Rat) ≤ 3), div_le_iff₀ (by norm_num : (0 : Rat) < 3)] at balance
    exact noCut_not_impossible (epsilon := epsilon.toRat) (input := value) (by linarith) range sign
      (by simpa only [mul_comm epsilon.toRat] using balance)
  | nand lhs rhs =>
    let a := signedUnit (layout.inputOf copy lhs) (layout.scaleCuts cuts)
    let b := signedUnit (layout.inputOf copy rhs) (layout.scaleCuts cuts)
    have aRange := signedUnit_bounds (layout.inputOf copy lhs) _ sorted
    have bRange := signedUnit_bounds (layout.inputOf copy rhs) _ sorted
    have delta := layout.nand_gate_difference copyFits gateFits inputs.1 inputs.2 ordered
    have combined : (difference (layout.gateAgent copy index (.nand lhs rhs)) cuts).toRat =
        (3 * signValue sign + a + b) / 5 := by
      dsimp only at delta
      rw [← show start = layout.gatePosition copy index from rfl, first, third] at delta
      rw [delta]
      dsimp only [a, b]
      ring
    rw [combined, abs_div, abs_of_nonneg (by norm_num : (0 : Rat) ≤ 5), div_le_iff₀ (by norm_num : (0 : Rat) < 5)] at balance
    exact noCut_nand_impossible (a := a) (b := b) small aRange bRange sign
      (by simpa only [mul_comm epsilon.toRat] using balance)

end TFNP.NDStrongTucker
