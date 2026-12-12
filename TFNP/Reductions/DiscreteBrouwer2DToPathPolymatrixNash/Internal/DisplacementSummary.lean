import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GoodSamples
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Displacements
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickRecovery
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Pairing
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Feedback

/-! # An exact fixed point supplies a trichromatic square -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open RegisterProgram DiscreteBrouwer2D
open scoped BigOperators
open Classical

abbrev Sample := Fin 9

noncomputable def goodSet (side : Nat) (s : State) : Finset Sample :=
  Finset.univ.filter (sampleGood side (s 0) (s 1))

noncomputable def colorCount (good : Finset Sample) (label : Sample → Color) (c : Color) : Rat :=
  ∑ j ∈ good, if label j = c then 1 else 0

noncomputable def summarize (good : Finset Sample) (label : Sample → Color) (detail : Sample → Rat × Rat) :
    Displacement where
  north := colorCount good label .north
  east := colorCount good label .east
  southwest := colorCount good label .southwest
  noiseX := ∑ j ∈ Finset.univ \ good, (detail j).1
  noiseY := ∑ j ∈ Finset.univ \ good, (detail j).2

private theorem count_nonnegative (good : Finset Sample) (label : Sample → Color) (c : Color) :
    0 ≤ colorCount good label c := by
  unfold colorCount
  exact Finset.sum_nonneg (fun j _ => by split <;> norm_num)

private theorem count_total (good : Finset Sample) (label : Sample → Color) :
    colorCount good label .north + colorCount good label .east + colorCount good label .southwest =
      (good.card : Rat) := by
  unfold colorCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have all (j : Sample) :
      ((if label j = .north then (1 : Rat) else 0) + (if label j = .east then 1 else 0)) +
        (if label j = .southwest then 1 else 0) = 1 := by cases label j <;> simp
  simp [all]

private theorem count_absent (good : Finset Sample) (label : Sample → Color) (c : Color)
    (missing : ∀ i ∈ good, label i ≠ c) : colorCount good label c = 0 := by
  unfold colorCount
  exact Finset.sum_eq_zero (fun j hj => ite_eq_right (missing j hj))

private theorem count_present (good : Finset Sample) (label : Sample → Color) (c : Color)
    (positive : 0 < colorCount good label c) : ∃ i ∈ good, label i = c := by
  by_contra! no
  exact positive.ne' (count_absent good label c no)

private theorem noise_bound (good : Finset Sample) (f : Sample → Rat)
    (count : 7 ≤ good.card) (bounded : ∀ i, |f i| ≤ 1) :
    |∑ i ∈ Finset.univ \ good, f i| ≤ 2 := by
  let bad := (Finset.univ : Finset Sample) \ good
  have n : bad.card ≤ 2 := by
    simp only [bad, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have h : (bad.card : Rat) ≤ 2 := by exact_mod_cast n
  calc
    _ ≤ ∑ i ∈ bad, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ bad, (1 : Rat) := Finset.sum_le_sum (fun i _ => bounded i)
    _ ≤ 2 := by simpa using h

theorem summary_admissible (good : Finset Sample) (label : Sample → Color)
    (detail : Sample → Rat × Rat) (count : 7 ≤ good.card)
    (bounded : ∀ i, |(detail i).1| ≤ 1 ∧ |(detail i).2| ≤ 1) :
    (summarize good label detail).Admissible := by
  have size : (7:Rat) ≤ good.card := by exact_mod_cast count
  have total := count_total good label
  have x := abs_le.mp (noise_bound good (fun i => (detail i).1) count (fun i => (bounded i).1))
  have y := abs_le.mp (noise_bound good (fun i => (detail i).2) count (fun i => (bounded i).2))
  exact ⟨count_nonnegative _ _ _, count_nonnegative _ _ _, count_nonnegative _ _ _,
    size.trans_eq total.symm, x.1, x.2, y.1, y.2⟩

theorem summary_displacement (good : Finset Sample) (label : Sample → Color)
    (detail : Sample → Rat × Rat) (goodColor : ∀ i ∈ good, detail i = colorEffect (label i)) :
    (summarize good label detail).dx = ∑ i, (detail i).1 ∧
      (summarize good label detail).dy = ∑ i, (detail i).2 := by
  have first (c : Color) : (colorEffect c).1 = (if c = .east then 1 else 0) -
      (if c = .southwest then 1 else 0) := by cases c <;> simp [colorEffect]
  have second (c : Color) : (colorEffect c).2 = (if c = .north then 1 else 0) -
      (if c = .southwest then 1 else 0) := by cases c <;> simp [colorEffect]
  have splitSum (f : Sample → Rat) : (∑ i ∈ good, f i) + ∑ i ∈ Finset.univ \ good, f i = ∑ i, f i := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ _)
  constructor
  · unfold Displacement.dx summarize colorCount
    rw [← Finset.sum_sub_distrib]
    have colors : (∑ j ∈ good, (colorEffect (label j)).1) = ∑ j ∈ good, (detail j).1 :=
      Finset.sum_congr rfl (fun j h => congrArg Prod.fst (goodColor j h).symm)
    simp only [first] at colors
    rw [colors, splitSum]
  · unfold Displacement.dy summarize colorCount
    rw [← Finset.sum_sub_distrib]
    have colors : (∑ j ∈ good, (colorEffect (label j)).2) = ∑ j ∈ good, (detail j).2 :=
      Finset.sum_congr rfl (fun j h => congrArg Prod.snd (goodColor j h).symm)
    simp only [second] at colors
    rw [colors, splitSum]

private theorem sampleCell_zero (side : Nat) (j : Sample) : sampleCell side 0 j = 0 := by
  unfold sampleCell Sampling.sample sampleBase
  rw [mul_zero, zero_add]
  have atMost : (j.val : Rat) + 1 ≤ 9 := by exact_mod_cast (show j.val + 1 ≤ 9 from j.isLt)
  have floor := Nat.floor_le (show (0 : Rat) ≤ ((j.val : Rat)+1)/20 by positivity)
  have below : (⌊((j.val : Rat)+1)/20⌋₊ : Rat) < 1 := by linarith
  have h : ⌊((j.val : Rat)+1)/20⌋₊ < 1 := by exact_mod_cast below
  omega

private theorem sampleCell_one (side : Nat) (sidePos : 0 < side) (j : Sample) :
    side-1 ≤ sampleCell side 1 j := by
  have cast : ((side-1 : Nat) : Rat) = (side : Rat)-1 := by
    exact_mod_cast (Nat.cast_sub (show 1 ≤ side by omega) : ((side-1 : Nat) : Int) = _)
  apply Nat.le_floor
  rw [cast, Sampling.sample, sampleBase, mul_one]
  exact le_add_of_nonneg_right (by positivity)

theorem sampleCells_span (side : Nat) (sidePos : 0 < side) (s : State) (bounds : InUnit s)
    (i : Nat) (j : Sample) :
    sampleCell side (s i) j = sampleCell side (s i) 0 ∨
      sampleCell side (s i) j = sampleCell side (s i) 0 + 1 := by
  have eq (k : Sample) : (sampleCell side (s i) k : Int) = ⌊Sampling.sample (sampleBase side (s i)) k⌋ :=
    Int.natCast_floor_eq_floor (sample_scaled_range side sidePos _ (bounds i) k).1
  have ⟨lo, hi⟩ := Sampling.floor_span (sampleBase side (s i)) j
  rw [← eq j, ← eq 0] at lo hi
  omega

theorem colors_of_fixed (g : Instance) (valid : g.valid = true) (s : State) (bounds : InUnit s)
    (fixed0 : run (compile (ThickGrid.axis g, netOf g)) s 0 = s 0)
    (fixed1 : run (compile (ThickGrid.axis g, netOf g)) s 1 = s 1) :
    hasAllColors (ThickGrid.squareColors g
      (sampleCell (4 * ThickGrid.side g) (s 0) 0) (sampleCell (4 * ThickGrid.side g) (s 1) 0)) = true := by
  let side := 4*ThickGrid.side g
  let axis := ThickGrid.axis g
  have sidePos : 0 < side := Nat.mul_pos (by decide) (ThickGrid.side_pos g)
  have scale : LinearFixpoint.powerFor (2,axis) = side := by
    rw [LinearFixpoint.powerFor_eq, ThickGrid.paddedSide]
  let input := run resetScratch s
  have inputBound := run_inUnit resetScratch s bounds
  have xEq : input 0 = s 0 := congrFun (resetScratch_correct s bounds) 0
  have yEq : input 1 = s 1 := congrFun (resetScratch_correct s bounds) 1
  let label := colorAt g side input
  let details := fun j : Sample => effect axis (netOf g) side input j.val
  let good := goodSet side input
  let averaged := summarize good label details
  have count : 7 ≤ good.card := by
    have h := Sampling.at_least_seven_good (sampleBase side (input 0)) (sampleBase side (input 1))
    convert h using 1
    congr 1
    ext i
    simp [good, goodSet, sampleGood]
  have bounded (j : Sample) : |(details j).1| ≤ 1 ∧ |(details j).2| ≤ 1 := by
    have state : InUnit (phase axis (netOf g) side input j.val) :=
      run_inUnit _ _ (run_inUnit _ _ inputBound)
    have signals := sampleSignals_inUnit axis (netOf g) side _ state
    exact drift_bounded (signals 6).1 (signals 6).2
  have isColor (j : Sample) (ok : j ∈ good) : details j = colorEffect (label j) :=
    effect_good g input inputBound j (Finset.mem_filter.mp ok).2
  have displacement := summary_displacement good label details isColor
  have admissible := summary_admissible good label details count bounded
  have width : 0 < g.axis.length := by
    simp only [Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  have noBottom (h : input 1 = 0) : averaged.east = 0 ∧ averaged.southwest = 0 := by
    have colored (j : Sample) : label j = .north := by
      change ThickGrid.color _ _ (sampleCell side (input 1) j) = _
      rw [h, sampleCell_zero]
      exact ThickGrid.color_bottom _ _ _ (Nat.zero_le _)
    exact ⟨count_absent good label .east (by simp [colored]),
      count_absent good label .southwest (by simp [colored])⟩
  have noLeft (h : input 0 = 0) : averaged.southwest = 0 := by
    change colorCount good label .southwest = 0
    apply count_absent
    intro j _
    change ThickGrid.color _ (sampleCell side (input 0) j) _ ≠ _
    rw [h, sampleCell_zero]
    exact ThickGrid.color_left_not_southwest _ _ _ (Nat.zero_le _)
  have noRight (h : input 0 = 1) : averaged.east = 0 := by
    change colorCount good label .east = 0
    apply count_absent
    intro j _
    change ThickGrid.color _ (sampleCell side (input 0) j) _ ≠ _
    rw [h]
    exact ThickGrid.color_right_not_east _ _ _ width
      ((show 2 * ThickGrid.side g - 1 ≤ side-1 by dsimp [side]; omega).trans (sampleCell_one _ sidePos j))
  have noTop (h : input 1 = 1) : averaged.north = 0 := by
    change colorCount good label .north = 0
    apply count_absent
    intro j _
    change ThickGrid.color _ _ (sampleCell side (input 1) j) ≠ _
    rw [h]
    exact ThickGrid.color_top_not_north _ _ _ width
      ((show 2 * ThickGrid.side g - 1 ≤ side-1 by dsimp [side]; omega).trans (sampleCell_one _ sidePos j))
  have formula := compiled_formula axis (netOf g) s bounds
  dsimp only at formula
  rw [scale, fixed0, fixed1, Caterpillar.sum_range_eq_sum_fin, Caterpillar.sum_range_eq_sum_fin] at formula
  have eX := formula.1.symm
  have eY := formula.2.symm
  change clip (s 0 + (∑ i, (details i).1)/64) = s 0 at eX
  change clip (s 1 + (∑ i, (details i).2)/64) = s 1 at eY
  rw [← displacement.1, ← xEq, div_eq_mul_inv, mul_comm _ (64 : Rat)⁻¹] at eX
  rw [← displacement.2, ← yEq, div_eq_mul_inv, mul_comm _ (64 : Rat)⁻¹] at eY
  have interior := averaged.interior admissible (inputBound 0) (inputBound 1) (by norm_num)
    noBottom noLeft noRight noTop eX eY
  obtain ⟨n,e,w⟩ := averaged.allColors_at_fixed admissible interior.1 interior.2 (by norm_num) eX eY
  have inSquare (j : Sample) : label j ∈ ThickGrid.squareColors g
      (sampleCell side (input 0) 0) (sampleCell side (input 1) 0) := by
    have x := sampleCells_span side sidePos input inputBound 0 j
    have y := sampleCells_span side sidePos input inputBound 1 j
    rcases x with x | x <;> rcases y with y | y <;> simp [label, colorAt, ThickGrid.squareColors, x, y]
  rw [← xEq, ← yEq]
  simp only [hasAllColors, Bool.and_eq_true, List.contains_iff_mem]
  obtain ⟨jn, _, hn⟩ := count_present good label .north n
  obtain ⟨je, _, he⟩ := count_present good label .east e
  obtain ⟨jw, _, hw⟩ := count_present good label .southwest w
  exact ⟨⟨hn ▸ inSquare jn, he ▸ inSquare je⟩, hw ▸ inSquare jw⟩

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
