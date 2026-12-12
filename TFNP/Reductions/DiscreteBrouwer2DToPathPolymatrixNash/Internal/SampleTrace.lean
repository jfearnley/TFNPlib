import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.SampleNet
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickSynthesis

/-! # Relate the nine executed samples to their geometric positions -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open RegisterProgram BooleanCircuit

def sampleSignals (axis : List Unit) (net : NandNetlist) (side : Nat) (s : State) : State :=
  run (readSignals net) (run (evaluateNet net)
    (run (readSample axis (40*side)) (run (nextSample side) s)))

theorem sample_run (axis : List Unit) (net : NandNetlist) (side : Nat) (s : State) :
    run (sample (axis,net,side)) s = run applySignals (sampleSignals axis net side s) := by
  simp only [sample, accumulate, sampleSignals, run_append]

theorem sampleSignals_inUnit (axis : List Unit) (net : NandNetlist) (side : Nat) (s : State)
    (bounded : InUnit s) : InUnit (sampleSignals axis net side s) :=
  run_inUnit _ _ (run_inUnit _ _ (run_inUnit _ _ (run_inUnit _ _ bounded)))

theorem sampleSignals_core (axis : List Unit) (net : NandNetlist) (side : Nat) (s : State) (bounded : InUnit s)
    (i : Nat) (inside : i < 4) :
    sampleSignals axis net side s i = run (nextSample side) s i := by
  unfold sampleSignals
  have b := run_inUnit (nextSample side) s bounded
  have b' := run_inUnit (readSample axis (40*side)) _ b
  have b'' := run_inUnit (evaluateNet net) _ b'
  rw [preserves_below b'' (by omega) inside (target_readSignals net),
    preserves_below b' (by omega) inside (target_evaluate net),
    preserves_below b (by omega) inside (target_sample_inputs axis (40*side))]

def phase (axis : List Unit) (net : NandNetlist) (side : Nat) (s : State) (i : Nat) : State :=
  run ((List.range i).flatMap (fun _ => sample (axis,net,side))) (run (prepare side) s)

@[simp] theorem phase_zero (axis : List Unit) (net : NandNetlist) (side : Nat) (s : State) :
    phase axis net side s 0 = run (prepare side) s := rfl

theorem phase_succ (axis : List Unit) (net : NandNetlist) (side : Nat) (s : State) (i : Nat) :
    phase axis net side s (i+1) = run (sample (axis,net,side)) (phase axis net side s i) := by
  simp only [phase, List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append]

def effect (axis : List Unit) (net : NandNetlist) (side : Nat) (s : State) (i : Nat) : Rat × Rat :=
  let r := sampleSignals axis net side (phase axis net side s i)
  drift (r 6) (r 7)

def atTime (side : Nat) (start : Rat) (i : Nat) : Rat :=
  contraction side * start + (i : Rat) / (20 * (side : Rat))

private theorem atTime_succ (side : Nat) (start : Rat) (i : Nat) :
    atTime side start (i + 1) = atTime side start i + 1 / (20 * (side : Rat)) := by
  unfold atTime
  rw [Nat.cast_add, Nat.cast_one, add_div]
  ring

theorem atTime_range (side : Nat) (valid : 0 < side) {start : Rat} (lo : 0 ≤ start) (hi : start ≤ 1)
    {i : Nat} (range : i ≤ 9) : 0 ≤ atTime side start i ∧ atTime side start i < 1 := by
  have contract := contraction_range side valid
  have max : contraction side * start ≤ contraction side := mul_le_of_le_one_right contract.1 hi
  have den : (0 : Rat) < 20 * (side : Rat) := by positivity
  have ceil : (i : Rat) ≤ 9 := by exact_mod_cast range
  have small : (i : Rat) / (20 * side) < 1 / (side : Rat) := by
    rw [div_lt_iff₀ den]
    have cancel : (1 : Rat) / side * (20 * side) = 20 := by field_simp
    rw [cancel]
    linarith
  exact ⟨add_nonneg (mul_nonneg contract.1 lo) (by positivity),
    (add_lt_add_of_le_of_lt max small).trans_le (by unfold contraction; linarith)⟩

theorem model_phase (axis : List Unit) (net : NandNetlist) (side : Nat) (valid : 0 < side)
    (s : State) (bounded : InUnit s) (i : Nat) (within : i ≤ 9) :
    let t := phase axis net side s i
    t 0 = atTime side (s 0) i ∧ t 1 = atTime side (s 1) i ∧
      t 2 = 1/4 + s 0/2 + ((List.range i).map (fun j => (effect axis net side s j).1)).sum/128 ∧
      t 3 = 1/4 + s 1/2 + ((List.range i).map (fun j => (effect axis net side s j).2)).sum/128 ∧
      1/4 + s 0/2 - (i : Rat)/128 ≤ t 2 ∧ t 2 ≤ 1/4 + s 0/2 + (i : Rat)/128 ∧
      1/4 + s 1/2 - (i : Rat)/128 ≤ t 3 ∧ t 3 ≤ 1/4 + s 1/2 + (i : Rat)/128 := by
  induction i with
  | zero =>
    obtain ⟨a,b,c,d⟩ := prepare_correct side valid s bounded
    simp [a,b,c,d,atTime]
  | succ i ih =>
    let prev := phase axis net side s i
    let signals := sampleSignals axis net side prev
    have inside : i ≤ 9 := by omega
    obtain ⟨a, b, c, d, e, f, g, h⟩ := ih inside
    have bounds : InUnit prev := run_inUnit _ _ (run_inUnit _ _ bounded)
    have sigBound : InUnit signals := sampleSignals_inUnit _ _ _ _ bounds
    have ix : prev 0 + 1/(20*(side : Rat)) ≤ 1 := by
      change prev 0 = atTime side (s 0) i at a
      rw [a, ← atTime_succ]
      exact (atTime_range side valid (bounded 0).1 (bounded 0).2 within).2.le
    have iy : prev 1 + 1/(20*(side : Rat)) ≤ 1 := by
      change prev 1 = atTime side (s 1) i at b
      rw [b, ← atTime_succ]
      exact (atTime_range side valid (bounded 1).1 (bounded 1).2 within).2.le
    obtain ⟨advanceX, advanceY, keepX, keepY⟩ := nextSample_correct side valid prev bounds ix iy
    have core (k : Nat) (hk : k < 4) : signals k = run (nextSample side) prev k :=
      sampleSignals_core _ _ _ _ bounds k hk
    have size : (i : Rat) ≤ 9 := by exact_mod_cast inside
    have safeX : 1/8 ≤ signals 2 ∧ signals 2 ≤ 7/8 := by
      rw [core 2 (by decide), keepX]
      constructor <;> linarith [e,f,(bounded 0).1,(bounded 0).2]
    have safeY : 1/8 ≤ signals 3 ∧ signals 3 ≤ 7/8 := by
      rw [core 3 (by decide), keepY]
      constructor <;> linarith [g,h,(bounded 1).1,(bounded 1).2]
    have add := applySignals_correct _ sigBound safeX safeY
    have bound := drift_bounded (b := signals 7) (sigBound 6).1 (sigBound 6).2
    have keep (k : Nat) (hk : k < 2) : run applySignals signals k = signals k :=
      preserves_below sigBound (by omega) hk applySignals_targets
    change prev 0 = _ at a
    change prev 1 = _ at b
    change prev 2 = _ at c
    change prev 3 = _ at d
    simp only [phase_succ, sample_run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [keep 0 (by decide), core 0 (by decide), advanceX, a, atTime_succ]
    · rw [keep 1 (by decide), core 1 (by decide), advanceY, b, atTime_succ]
    · rw [add.1, core 2 (by decide), keepX, c, List.range_succ, List.map_append,
        List.map_singleton, List.sum_append, List.sum_singleton]
      change _ + (effect axis net side s i).1/128 = _
      ring
    · rw [add.2, core 3 (by decide), keepY, d, List.range_succ, List.map_append,
        List.map_singleton, List.sum_append, List.sum_singleton]
      change _ + (effect axis net side s i).2/128 = _
      ring
    · rw [add.1, core 2 (by decide), keepX, Nat.cast_add, Nat.cast_one]
      linarith [(abs_le.mp bound.1).1]
    · rw [add.1, core 2 (by decide), keepX, Nat.cast_add, Nat.cast_one]
      linarith [(abs_le.mp bound.1).2]
    · rw [add.2, core 3 (by decide), keepY, Nat.cast_add, Nat.cast_one]
      linarith [(abs_le.mp bound.2).1]
    · rw [add.2, core 3 (by decide), keepY, Nat.cast_add, Nat.cast_one]
      linarith [(abs_le.mp bound.2).2]

theorem compiled_formula (axis : List Unit) (net : NandNetlist) (s : State) (bounded : InUnit s) :
    let side := LinearFixpoint.powerFor (2,axis)
    let input := run resetScratch s
    let sumX := ((List.range 9).map fun j => (effect axis net side input j).1).sum
    let sumY := ((List.range 9).map fun j => (effect axis net side input j).2).sum
    run (compile (axis,net)) s 0 = clip (s 0 + sumX/64) ∧
      run (compile (axis,net)) s 1 = clip (s 1 + sumY/64) := by
  let side := LinearFixpoint.powerFor (2,axis)
  have sidePos : 0 < side := by dsimp [side]; rw [LinearFixpoint.powerFor_eq]; positivity
  let input := run resetScratch s
  have inputBounds := run_inUnit resetScratch s bounded
  let t := phase axis net side input 9
  have tBounds : InUnit t := run_inUnit _ _ (run_inUnit _ _ inputBounds)
  have out := finish_correct t tBounds
  have reset0 : input 0 = s 0 := preserves_below bounded (by decide) (lower := 2)
    (by decide) (by simp [TargetsFrom, resetScratch])
  have reset1 : input 1 = s 1 := preserves_below bounded (by decide) (lower := 2)
    (by decide) (by simp [TargetsFrom, resetScratch])
  simp only [compile, run_append]
  change run finish t 0 = _ ∧ run finish t 1 = _
  rw [out.1, out.2]
  obtain ⟨_, _, sx, sy, _⟩ := model_phase axis net side sidePos input inputBounds 9 (by decide)
  change t 2 = _ at sx
  change t 3 = _ at sy
  rw [sx, sy, reset0, reset1]
  constructor <;> congr 1 <;> ring

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
