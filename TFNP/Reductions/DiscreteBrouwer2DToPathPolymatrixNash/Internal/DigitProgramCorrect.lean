import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.NetEvaluation
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.DigitExtraction
import TFNP.Problems.DiscreteBrouwer2D.Coordinates

/-! # The digit program packs the coordinates of every well-positioned sample -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open RegisterProgram PackedBits Kuhn

def highBits : Nat → Nat → Bits
  | 0, _ => []
  | n+1, m => (decide (2^n ≤ m)) :: highBits n (m % 2^n)

@[simp] theorem highBits_length (n m : Nat) : (highBits n m).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [highBits, ih]

private theorem decode_snoc (bits : Bits) (digit : Bool) :
    decodeSlot (bits ++ [digit]) = decodeSlot bits + 2^bits.length * (if digit then 1 else 0) := by
  induction bits with
  | nil => simp [decodeSlot]
  | cons bit rest ih =>
    simp only [List.cons_append, List.length_cons, decodeSlot, ih, pow_succ]
    ring

theorem highBits_reverse (n m : Nat) (inside : m < 2^n) :
    (highBits n m).reverse = encodeSlot n m := by
  apply DiscreteBrouwer2D.decodeSlot_injective_at_width (by simp)
  rw [decodeSlot_encodeSlot _ _ inside]
  induction n generalizing m with
  | zero => simpa only [highBits, List.reverse_nil, decodeSlot] using (show m = 0 by simpa using inside).symm
  | succ n ih =>
    have sidePos : 0 < (2:Nat)^n := by positivity
    simp only [highBits, List.reverse_cons, decode_snoc, List.length_reverse, highBits_length,
      decide_eq_true_eq, ih _ (Nat.mod_lt _ sidePos)]
    rw [pow_succ] at inside
    by_cases h : m < 2^n
    · rw [ite_eq_right (Nat.not_le_of_lt h), Nat.mod_eq_of_lt h]
      simp
    · have le : 2^n ≤ m := Nat.le_of_not_gt h
      have diff : m - 2^n < 2^n := by omega
      rw [ite_eq_left le, Nat.mod_eq_sub_mod le, Nat.mod_eq_of_lt diff]
      omega

private def digitSteps (s : Nat) : Program :=
  let amplify := 40*s
  [⟨7, .constant ⟨Int.ofNat (amplify / 2 - 1), amplify⟩⟩,
   ⟨6, .sub 5 7⟩, ⟨6, .scale ⟨Int.ofNat amplify, 1⟩ 6⟩,
   ⟨7, .scale ⟨1, 2⟩ 6⟩, ⟨5, .sub 5 7⟩, ⟨5, .scale ⟨2, 1⟩ 5⟩]

private theorem digitSteps_eq (side : Nat) (s : State) (bounded : InUnit s) (positive : 0 < side) :
    let t := run (digitSteps side) s
    t 4 = s 4 ∧ t 6 = extractDigit side (s 5) ∧ t 5 = digitRemainder (s 5) (extractDigit side (s 5)) := by
  have den : (0 : Rat) < 40 * (side : Rat) := by positivity
  have s1 : (1 : Rat) ≤ side := by exact_mod_cast (show 1 ≤ side by omega)
  have threshold : (⟨Int.ofNat ((40*side)/2 - 1), 40*side⟩ : Rational).toRat =
      1 / 2 - 1 / (40 * (side : Rat)) := by
    rw [Rational.toRat_eq_div]
    have half : 40 * side / 2 = 20 * side := by omega
    rw [half]
    norm_num [Nat.cast_mul, Nat.cast_sub (show 1 ≤ 20*side by omega)]
    field_simp
    ring
  have thresholdRange : 0 ≤ (1/2 - 1/(40*(side : Rat))) ∧ (1/2 - 1/(40*(side : Rat))) ≤ 1 := by
    have invLe : 1 / (40 * (side : Rat)) ≤ 1/2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have invNonnegative : 0 ≤ 1 / (40 * (side : Rat)) := by positivity
    constructor <;> linarith
  have clipped := clip_eq_of_inUnit thresholdRange.1 thresholdRange.2
  have half : (⟨1, 2⟩ : Rational).toRat = 1/2 := by norm_num [Rational.toRat_eq_div]
  have twice : (⟨2, 1⟩ : Rational).toRat = 2 := by norm_num [Rational.toRat_eq_div]
  have amp' : (⟨40 * (side : Int), 1⟩ : Rational).toRat = 40 * (side : Rat) := by
    norm_num [Rational.toRat_eq_div]
  have threshold' : (⟨((40*side/2-1 : Nat) : Int), 40*side⟩ : Rational).toRat =
      1/2 - 1/(40*(side : Rat)) := threshold
  simp [digitSteps, run, Step.run, Step.gateAt, Gate.eval, clip_clip, half, twice, extractDigit,
    digitRemainder, clip_eq_of_inUnit (bounded 4).1 (bounded 4).2,
    clip_eq_of_inUnit (bounded 5).1 (bounded 5).2]
  rw [amp', threshold', clipped]
  simp [one_div, mul_inv_rev]

theorem takeDigit_correct (taken : List Unit) (s : State) (bound : InUnit s) (side n whole : Nat)
    (hasPlace : 2^(n+1) ≤ side) (validWhole : whole < 2^(n+1)) (frac : Rat)
    (fracLow : 0 ≤ frac) (fracHigh : frac ≤ 39/40)
    (stored : Bits) (counts : taken.length = stored.length) (previous : s 4 = packed stored)
    (current : s 5 = ((whole : Rat) + frac) / 2^(n+1)) :
    let t := run (takeDigit (40*side, taken)) s
    t 4 = packed (stored ++ [decide (2^n ≤ whole)]) ∧ t 5 = ((whole % 2^n : Nat) + frac) / 2^n := by
  let t := run (digitSteps side) s
  have tb : InUnit t := run_inUnit _ _ bound
  have sidePos : 0 < side := lt_of_lt_of_le (by positivity) hasPlace
  have laws : t 4 = s 4 ∧ t 6 = extractDigit side (s 5) ∧
      t 5 = digitRemainder (s 5) (extractDigit side (s 5)) := digitSteps_eq side s bound sidePos
  have pos : 0 < (2 : Nat)^n := by positivity
  have width : 2 * 2^n ≤ side := by simpa [pow_succ, Nat.mul_comm] using hasPlace
  have fits : whole < 2 * 2^n := by simpa [pow_succ, Nat.mul_comm] using validWhole
  have exactDigit := extract_digit_and_remainder side (2^n) whole frac pos fits width fracLow fracHigh
  let b : Bool := decide (2^n ≤ whole)
  have bitEq : bitValue b = (if whole < 2^n then (0 : Rat) else 1) := by
    by_cases h : whole < 2^n
    · simp [b, bitValue, h, Nat.not_le_of_lt h]
    · simp [b, bitValue, h, Nat.le_of_not_gt h]
  have arithmetic : t 6 = bitValue b ∧ t 5 = ((whole % 2^n : Nat) + frac) / 2^n := by
    rw [laws.2.1, laws.2.2, bitEq, current, pow_succ, mul_comm (2^n : Rat)]
    dsimp only at exactDigit
    simp only [Nat.cast_pow, Nat.cast_ofNat] at exactDigit
    rw [exactDigit.1]
    exact ⟨rfl, exactDigit.2⟩
  change run (digitSteps side ++ appendBit taken 6) s 4 = _ ∧
    run (digitSteps side ++ appendBit taken 6) s 5 = _
  rw [run_append]
  exact ⟨appendBit_correct _ t tb stored b counts (laws.1.trans previous) 6 (by decide)
      (by decide) arithmetic.1,
    (appendBit_preserves _ t tb 6 5 (by decide) (by decide) (by decide)).trans arithmetic.2⟩

theorem readDigits_correct (remaining seen : List Unit) (s : State) (bound : InUnit s) (side whole : Nat)
    (sideBound : 2^remaining.length ≤ side) (validWhole : whole < 2^remaining.length) (frac : Rat)
    (fracLow : 0 ≤ frac) (fracHigh : frac ≤ 39 / 40)
    (stored : Bits) (counts : seen.length = stored.length) (previous : s 4 = packed stored)
    (current : s 5 = ((whole : Rat) + frac) / 2^remaining.length) :
    run (readDigits (40*side) seen remaining) s 4 = packed (stored ++ highBits remaining.length whole) := by
  induction remaining generalizing seen s stored whole with
  | nil => simpa [readDigits, run, highBits] using previous
  | cons tick rest ih =>
    simp only [readDigits, run_append, List.length_cons, highBits]
    have nextDigit := takeDigit_correct seen s bound side rest.length whole sideBound validWhole frac
      fracLow fracHigh stored counts previous current
    have nextWidth : 2^rest.length ≤ side := by
      rw [List.length_cons, pow_succ] at sideBound
      omega
    let digit : Bool := decide (2^rest.length ≤ whole)
    have seenLength : (() :: seen).length = (stored ++ [digit]).length := by simp [counts]
    rw [ih _ _ (run_inUnit _ _ bound) _ nextWidth (Nat.mod_lt _ (by positivity)) _ seenLength nextDigit.1 nextDigit.2]
    simp only [List.append_assoc, List.singleton_append, digit]

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
