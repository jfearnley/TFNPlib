import TFNP.Data.RationalArithmetic
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.PackedBits

/-! # Register-level correctness of packed bit lookup -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.PackedBits

open RegisterProgram

private theorem const_eighth : (⟨1, 8⟩ : Rational).toRat = 1 / 8 := by
  norm_num [Rational.toRat_eq_div]

private theorem const_eight : (⟨8, 1⟩ : Rational).toRat = 8 := by
  norm_num [Rational.toRat_eq_div]

private theorem const_quarter : (⟨1, 4⟩ : Rational).toRat = 1 / 4 := by
  norm_num [Rational.toRat_eq_div]

private theorem const_four : (⟨4, 1⟩ : Rational).toRat = 4 := by
  norm_num [Rational.toRat_eq_div]

theorem readLeading_correct (d : Scratch) (s : State) :
    run (readLeading d) s d.index = leading (clip (s 5)) := by
  have eighth : clip ((8 : Rat)⁻¹) = (8 : Rat)⁻¹ :=
    clip_eq_of_inUnit (by norm_num) (by norm_num)
  cases d <;>
    simp [readLeading, Scratch.index, run, Step.run, Step.gateAt, Gate.eval, leading,
      const_eight, const_eighth, eighth]

theorem shift_correct (d : Scratch) (s : State) (bounds : InUnit s) :
    run (shift d) s 5 = dropLeading (s 5) := by
  have untouched : run (readLeading d) s 5 = s 5 := by
    apply run_preserves _ _ bounds _ (by decide)
    cases d <;> simp [readLeading, Scratch.index]
  have extracted := readLeading_correct d s
  rw [clip_eq_of_inUnit (bounds 5).1 (bounds 5).2] at extracted
  unfold shift
  rw [run_append]
  generalize run (readLeading d) s = t at untouched extracted ⊢
  cases d
  all_goals
    simp only [Scratch.index] at extracted
    simp [Scratch.index, run, Step.run, Step.gateAt, Gate.eval, dropLeading,
      const_four, const_quarter, untouched, extracted, div_eq_mul_inv,
      clip_eq_of_inUnit (bounds 5).1 (bounds 5).2]
    rw [mul_comm (4 : Rat)⁻¹]

private theorem packed_shift (d : Scratch) (s : State) (bound : InUnit s) (bits : List Bool)
    (value : s 5 = packed bits) :
    run (shift d) s 5 = packed (bits.drop 1) := by
  rw [shift_correct d s bound, value]
  cases bits with
  | nil => norm_num [packed, dropLeading, leading, clip]
  | cons b tail => exact dropLeading_packed b tail

private theorem packed_shifts (d : Scratch) (n : Nat) (s : State) (bound : InUnit s) (bits : List Bool)
    (value : s 5 = packed bits) :
    run ((List.range n).flatMap (fun _ => shift d)) s 5 = packed (bits.drop n) := by
  induction n with
  | zero => exact value
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append,
      packed_shift _ _ (run_inUnit _ _ bound) _ ih, List.drop_drop]

theorem fetch_correct (d : Scratch) (ticks : List Unit) (s : State) (bound : InUnit s) (bits : List Bool)
    (value : s 4 = packed bits) :
    run (fetch d ticks) s d.index = bitValue (bits[ticks.length]?.getD false) := by
  let t := run [⟨5, .copy 4⟩] s
  have vt : t 5 = packed bits := by
    simpa [t, run, Step.run, Step.gateAt, Gate.eval, clip_eq_of_inUnit (bound 4).1 (bound 4).2] using value
  let shifts := (List.range ticks.length).flatMap (fun _ => shift d)
  have vb := packed_shifts d ticks.length t (run_inUnit _ _ bound) bits vt
  have remains := run_inUnit shifts t (run_inUnit _ _ bound) 5
  rw [fetch, run_append, run_append, readLeading_correct, clip_eq_of_inUnit remains.1 remains.2, vb]
  have cell : (bits.drop ticks.length)[0]? = bits[ticks.length]? := by simp
  rw [← cell]
  cases bits.drop ticks.length with
  | nil => norm_num [packed, leading, clip, bitValue]
  | cons b tail => exact leading_packed b tail

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.PackedBits
