import TFNP.Problems.DiscreteBrouwer2D
import TFNP.Data.BitSlots

/-! # Numerical interpretation of the discrete Brouwer grid -/

namespace TFNP.DiscreteBrouwer2D

open Kuhn

theorem next_length (bits : Bits) : (next bits).length = bits.length := by
  induction bits with
  | nil => rfl
  | cons b tail ih => cases b <;> simp [next, ih]

theorem decodeSlot_lt (bits : Bits) : decodeSlot bits < 2^bits.length := by
  induction bits with
  | nil => decide
  | cons b tail ih =>
    rw [decodeSlot, List.length_cons, Nat.pow_succ]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem allFalse_iff (bits : Bits) : bits.all (! ·) = true ↔ decodeSlot bits = 0 := by
  induction bits with
  | nil => decide
  | cons b tail ih =>
    cases b with
    | false =>
      change tail.all (! ·) = true ↔ 0 + 2 * decodeSlot tail = 0
      rw [ih]
      omega
    | true =>
      change false = true ↔ 1 + 2 * decodeSlot tail = 0
      simp

theorem allTrue_iff (bits : Bits) : bits.all id = true ↔ decodeSlot bits + 1 = 2^bits.length := by
  induction bits with
  | nil => decide
  | cons b tail ih =>
    rw [List.length_cons, Nat.pow_succ]
    have bound := decodeSlot_lt tail
    cases b with
    | false =>
      change false = true ↔ 0 + 2 * decodeSlot tail + 1 = 2^tail.length * 2
      simp only [Bool.false_eq_true, false_iff]
      omega
    | true =>
      change tail.all id = true ↔ 1 + 2 * decodeSlot tail + 1 = 2^tail.length * 2
      rw [ih]
      omega

theorem decodeSlot_next (bits : Bits) (inside : bits.all id = false) :
    decodeSlot (next bits) = decodeSlot bits + 1 := by
  induction bits with
  | nil => simp at inside
  | cons b tail ih =>
    cases b with
    | false => simp [next, decodeSlot, Nat.add_comm]
    | true =>
      have ht : tail.all id = false := by simpa using inside
      simp only [next, decodeSlot, Bool.false_eq_true, ↓reduceIte, ih ht]
      omega

theorem decodeSlot_injective_at_width {a b : Bits} (width : a.length = b.length)
    (same : decodeSlot a = decodeSlot b) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.mp width.symm).symm
  | cons head tail ih =>
    cases b with
    | nil => simp at width
    | cons leading rest =>
      have sizes := Nat.succ.inj width
      cases head <;> cases leading <;>
        simp only [decodeSlot, Bool.false_eq_true, ↓reduceIte] at same
      · exact congrArg (false :: ·) (ih sizes (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih sizes (by omega))

theorem next_writeSlot (axis : List Unit) {i : Nat} (fits : i + 1 < 2^axis.length) :
    next (writeSlot (axis, i)) = writeSlot (axis, i + 1) := by
  rw [writeSlot_eq, writeSlot_eq]
  have notMax : (encodeSlot axis.length i).all id = false := by
    by_contra! maxed
    have atEnd : (encodeSlot axis.length i).all id = true := by simpa using maxed
    have equality := (allTrue_iff _).mp atEnd
    rw [encodeSlot_length, decodeSlot_encodeSlot _ _ (by omega)] at equality
    omega
  apply decodeSlot_injective_at_width (by rw [next_length, encodeSlot_length, encodeSlot_length])
  rw [decodeSlot_next _ notMax, decodeSlot_encodeSlot _ _ (by omega), decodeSlot_encodeSlot _ _ fits]

end TFNP.DiscreteBrouwer2D
