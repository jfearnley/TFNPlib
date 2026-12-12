import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.SampleTrace

/-! # Good samples yield the exact color of the cell they occupy -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open RegisterProgram BooleanCircuit Kuhn PackedBits

def sampleBase (side : Nat) (x : Rat) : Rat := ((side : Rat) - 1) * x

def sampleCell (side : Nat) (x : Rat) (j : Fin 9) : Nat := ⌊Sampling.sample (sampleBase side x) j⌋₊

def sampleGood (side : Nat) (x y : Rat) (j : Fin 9) : Prop :=
  ¬ Sampling.bad (Sampling.sample (sampleBase side x) j) ∧
    ¬ Sampling.bad (Sampling.sample (sampleBase side y) j)

noncomputable def netOf (g : DiscreteBrouwer2D.Instance) : NandNetlist :=
  (ThickGrid.circuit g).assembleNandNetlist

def colorAt (g : DiscreteBrouwer2D.Instance) (side : Nat) (s : State) (j : Fin 9) :
    DiscreteBrouwer2D.Color :=
  ThickGrid.color g (sampleCell side (s 0) j) (sampleCell side (s 1) j)

def colorEffect : DiscreteBrouwer2D.Color → Rat × Rat
  | .north => (0, 1)
  | .east => (1, 0)
  | .southwest => (-1, -1)

private theorem sample_scale (side : Nat) (pos : 0 < side) (x : Rat) (j : Fin 9) :
    Sampling.sample (sampleBase side x) j / side = atTime side x (j.val+1) := by
  unfold Sampling.sample sampleBase atTime contraction
  have nonzero : (side : Rat) ≠ 0 := by positivity
  push_cast
  field_simp [nonzero]

theorem sample_scaled_range (side : Nat) (sidePos : 0 < side) (x : Rat) (bounds : 0 ≤ x ∧ x ≤ 1)
    (j : Fin 9) :
    0 ≤ Sampling.sample (sampleBase side x) j ∧ Sampling.sample (sampleBase side x) j < side := by
  have range := atTime_range side sidePos bounds.1 bounds.2 (show j.val + 1 ≤ 9 from j.isLt)
  have den : (0 : Rat) < side := by positivity
  rw [← sample_scale side sidePos x j] at range
  refine ⟨?_, (div_lt_one den).mp range.2⟩
  by_contra! neg
  exact (not_lt_of_ge range.1) (div_neg_of_neg_of_pos neg den)

theorem sampleCell_lt (side : Nat) (sidePos : 0 < side) (x : Rat) (bounds : 0 ≤ x ∧ x ≤ 1) (j : Fin 9) :
    sampleCell side x j < side := by
  obtain ⟨lower, upper⟩ := sample_scaled_range side sidePos x bounds j
  have h : (sampleCell side x j : Rat) < side := (Nat.floor_le lower).trans_lt upper
  exact_mod_cast h

theorem sampleCell_fraction (side : Nat) (sidePos : 0 < side) (x : Rat) (bounds : 0 ≤ x ∧ x ≤ 1)
    (j : Fin 9) (good : ¬ Sampling.bad (Sampling.sample (sampleBase side x) j)) :
    0 ≤ Sampling.sample (sampleBase side x) j - (sampleCell side x j : Rat) ∧
      Sampling.sample (sampleBase side x) j - (sampleCell side x j : Rat) ≤ 39/40 := by
  have low := (sample_scaled_range side sidePos x bounds j).1
  have step : ((sampleCell side x j : Nat) : Int) = ⌊Sampling.sample (sampleBase side x) j⌋ :=
    Int.natCast_floor_eq_floor low
  refine ⟨sub_nonneg.mpr (Nat.floor_le low), ?_⟩
  simp only [Sampling.bad, not_lt] at good
  have cast : (⌊Sampling.sample (sampleBase side x) j⌋ : Rat) = (sampleCell side x j : Rat) := by
    rw [← step, Int.cast_natCast]
  simpa only [cast] using good

theorem effect_good (g : DiscreteBrouwer2D.Instance) (s : State) (bounded : InUnit s)
    (j : Fin 9) (good : sampleGood (4 * ThickGrid.side g) (s 0) (s 1) j) :
    effect (ThickGrid.axis g) (netOf g) (4*ThickGrid.side g) s j.val =
      colorEffect (colorAt g (4*ThickGrid.side g) s j) := by
  let axis := ThickGrid.axis g
  let net := netOf g
  let side := 4 * ThickGrid.side g
  have size : side = 2^axis.length := (ThickGrid.paddedSide g).symm
  have sidePos : 0 < side := Nat.mul_pos (by decide) (ThickGrid.side_pos g)
  let t := phase axis net side s j.val
  let moved := run (nextSample side) t
  let unpacked := run (readSample axis (40*side)) moved
  let computed := run (evaluateNet net) unpacked
  let signals := run (readSignals net) computed
  have tb : InUnit t := run_inUnit _ _ (run_inUnit _ _ bounded)
  have mb : InUnit moved := run_inUnit _ _ tb
  have ub : InUnit unpacked := run_inUnit _ _ mb
  have cb : InUnit computed := run_inUnit _ _ ub
  have sb : InUnit signals := run_inUnit _ _ cb
  obtain ⟨afterX, afterY, _⟩ := model_phase axis net side sidePos s bounded (j.val+1) j.isLt
  rw [phase_succ, sample_run] at afterX afterY
  have keep (i : Nat) (h : i < 2) : run applySignals signals i = moved i :=
    (preserves_below sb (by omega) h applySignals_targets).trans (sampleSignals_core _ _ _ _ tb _ (by omega))
  change run applySignals signals 0 = _ at afterX
  change run applySignals signals 1 = _ at afterY
  rw [keep 0 (by decide), ← sample_scale side sidePos (s 0) j] at afterX
  rw [keep 1 (by decide), ← sample_scale side sidePos (s 1) j] at afterY
  let mx := sampleCell side (s 0) j
  let my := sampleCell side (s 1) j
  let fx := Sampling.sample (sampleBase side (s 0)) j - (mx : Rat)
  let fy := Sampling.sample (sampleBase side (s 1)) j - (my : Rat)
  have xx : moved 0 = ((mx : Rat)+fx)/side := by rw [afterX]; dsimp [fx]; ring
  have yy : moved 1 = ((my : Rat)+fy)/side := by rw [afterY]; dsimp [fy]; ring
  have px := sampleCell_fraction side sidePos (s 0) (bounded 0) j good.1
  have py := sampleCell_fraction side sidePos (s 1) (bounded 1) j good.2
  have ix := sampleCell_lt side sidePos (s 0) (bounded 0) j
  have iy := sampleCell_lt side sidePos (s 1) (bounded 1) j
  let input := highBits axis.length mx ++ highBits axis.length my
  have packedInput : unpacked 4 = packed input :=
    readSample_correct axis side moved mb size mx my fx fy ix iy px.1 py.1 px.2 py.2 xx yy
  have wires : input.length = 2*axis.length := by simp [input]; omega
  have eval := ThickGrid.circuit_correct g input wires
  have width : input.length = net.inputs.length := by
    change input.length = (ThickGrid.circuit g).assembleNandNetlist.inputs.length
    rw [assembleNandNetlist_eq]
    simpa only [toNandNetlist, inputWidth] using wires.trans eval.2.1.symm
  have packedNet := evaluateNet_correct net input width unpacked ub packedInput
  have read := readSignals_correct net input width computed cb packedNet
  have outputs : net.eval input = ThickGrid.colorBits (colorAt g side s j) := by
    change (ThickGrid.circuit g).assembleNandNetlist.eval input = _
    rw [assembleNandNetlist_eq, toNandNetlist_correct, eval.2.2.2]
    have hx : mx < 2^axis.length := size ▸ ix
    have hy : my < 2^axis.length := size ▸ iy
    have ex : highBits axis.length mx = (encodeSlot axis.length mx).reverse := by
      rw [← highBits_reverse _ _ hx, List.reverse_reverse]
    have ey : highBits axis.length my = (encodeSlot axis.length my).reverse := by
      rw [← highBits_reverse _ _ hy, List.reverse_reverse]
    rw [show input = (encodeSlot axis.length mx).reverse ++ (encodeSlot axis.length my).reverse by simp only [input, ex, ey]]
    exact ThickGrid.label_encoded g mx my hx hy
  change signals 6 = _ ∧ signals 7 = _ at read
  change drift (signals 6) (signals 7) = _
  rw [read.1, read.2, outputs, drift_color]
  rfl

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
