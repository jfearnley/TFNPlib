import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.DigitProgramCorrect
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickLabel

/-! # Sample signals yield bounded rational displacements -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open RegisterProgram PackedBits BooleanCircuit ThickGrid

def drift (a b : Rat) : Rat × Rat :=
  let southwest := clip (clip (1-a) - b)
  (clip (b-a) - southwest, a - southwest)

theorem drift_bounded {a b : Rat} (lo : 0 ≤ a) (hi : a ≤ 1) :
    |(drift a b).1| ≤ 1 ∧ |(drift a b).2| ≤ 1 := by
  have ⟨sw0, sw1⟩ := clip_inUnit (clip (1-a) - b)
  have ⟨e0, e1⟩ := clip_inUnit (b-a)
  unfold drift
  constructor <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem drift_color (c : DiscreteBrouwer2D.Color) :
    drift (bitValue ((colorBits c)[0]?.getD false)) (bitValue ((colorBits c)[1]?.getD false)) =
      match c with
      | .north => (0, 1)
      | .east => (1, 0)
      | .southwest => (-1, -1) := by
  cases c <;> norm_num [drift, bitValue, colorBits, clip]

theorem applySignals_targets (st : Step) (inProgram : st ∈ applySignals) : 2 ≤ st.target := by
  simp only [applySignals, List.mem_cons, List.not_mem_nil, or_false] at inProgram
  rcases inProgram with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem weight_value : weight.toRat = 1/128 := by norm_num [weight, Rational.toRat_eq_div]

theorem applySignals_correct (s : State) (bounds : InUnit s)
    (x : 1/8 ≤ s 2 ∧ s 2 ≤ 7/8) (y : 1/8 ≤ s 3 ∧ s 3 ≤ 7/8) :
    let d := drift (s 6) (s 7)
    run applySignals s 2 = s 2 + d.1 / 128 ∧
      run applySignals s 3 = s 3 + d.2 / 128 := by
  let e := clip (s 7-s 6)
  let sw := clip (clip (1-s 6) - s 7)
  have eb := clip_inUnit (s 7-s 6)
  have sb := clip_inUnit (clip (1-s 6) - s 7)
  have clippedOne : clip 1 = 1 := clip_eq_of_inUnit (by norm_num) (by norm_num)
  have interior2 : clip (s 2 + e / 128) = s 2 + e / 128 := by
    apply clip_eq_of_inUnit <;> linarith [eb.1, eb.2, x.1, x.2]
  have interior3 : clip (s 3 + s 6 / 128) = s 3 + s 6 / 128 := by
    apply clip_eq_of_inUnit <;> linarith [(bounds 6).1, (bounds 6).2, y.1, y.2]
  have result2 : clip (s 2 + e / 128 - sw / 128) = s 2 + e / 128 - sw / 128 := by
    apply clip_eq_of_inUnit <;> linarith [eb.1, eb.2, sb.1, sb.2, x.1, x.2]
  have result3 : clip (s 3 + s 6 / 128 - sw / 128) = s 3 + s 6 / 128 - sw / 128 := by
    apply clip_eq_of_inUnit <;> linarith [(bounds 6).1, (bounds 6).2, sb.1, sb.2, y.1, y.2]
  have scale (q : Rat) (range : 0 ≤ q ∧ q ≤ 1) : clip ((128 : Rat)⁻¹ * q) = q / 128 := by
    rw [show (128 : Rat)⁻¹ * q = q / 128 by ring]
    exact clip_eq_of_inUnit (by linarith [range.1]) (by linarith [range.2])
  have oneRat : (⟨1, 1⟩ : Rational).toRat = 1 := rfl
  have nameE : clip (s 7 - s 6) = e := rfl
  have nameS : clip (clip (1 - s 6) - s 7) = sw := rfl
  simp [applySignals, run, Step.run, Step.gateAt, Gate.eval, weight_value, one, oneRat, clippedOne,
    clip_clip, drift, clip_eq_of_inUnit (bounds 2).1 (bounds 2).2,
    clip_eq_of_inUnit (bounds 3).1 (bounds 3).2,
    clip_eq_of_inUnit (bounds 6).1 (bounds 6).2, clip_eq_of_inUnit (bounds 7).1 (bounds 7).2,
    nameE, nameS]
  rw [scale e eb, scale sw sb, scale (s 6) (bounds 6), interior2, interior3, result2, result3]
  constructor <;> ring

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
