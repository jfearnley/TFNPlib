import TFNP.Data.Circuit.Boolean
import TFNP.Data.RationalOrder

/-! # Unsigned values of Boolean circuit outputs -/

namespace TFNP.LocalOpt

def unsignedStep (value : Nat) (bit : Bool) : Nat := 2 * value + (if bit then 1 else 0)

def unsigned (bits : Bits) : Nat := bits.foldl unsignedStep 0

theorem unsigned_accumulator (bits : Bits) (start : Nat) :
    bits.foldl unsignedStep start = 2 ^ bits.length * start + unsigned bits := by
  induction bits generalizing start with
  | nil => simp [unsigned]
  | cons b rest ih =>
    change rest.foldl unsignedStep (unsignedStep start b) =
      2 ^ (rest.length + 1) * start + rest.foldl unsignedStep (unsignedStep 0 b)
    rw [ih, ih]
    simp only [unsignedStep, Nat.mul_zero, Nat.zero_add, Nat.pow_succ]
    ring

theorem unsigned_append (left right : Bits) :
    unsigned (left ++ right) = 2 ^ right.length * unsigned left + unsigned right := by
  simpa only [unsigned, List.foldl_append] using unsigned_accumulator right (unsigned left)

@[simp] theorem unsigned_cons_false (bits : Bits) : unsigned (false :: bits) = unsigned bits := by
  rfl

@[simp] theorem unsigned_cons_true (bits : Bits) :
    unsigned (true :: bits) = 2 ^ bits.length + unsigned bits := by
  change bits.foldl unsignedStep 1 = _
  rw [unsigned_accumulator, Nat.mul_one]

theorem unsigned_lt_pow (bits : Bits) : unsigned bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    cases b <;> simp only [unsigned_cons_false, unsigned_cons_true, List.length_cons, Nat.pow_succ] <;>
      omega

theorem unsigned_injective_of_length_eq {left right : Bits} (width : left.length = right.length)
    (value : unsigned left = unsigned right) : left = right := by
  induction left generalizing right with
  | nil => exact (List.length_eq_zero_iff.mp width.symm).symm
  | cons a tail ih =>
    cases right with
    | nil => simp at width
    | cons b other =>
      have sizes : tail.length = other.length := Nat.succ.inj width
      have leftBound := unsigned_lt_pow tail
      have rightBound := unsigned_lt_pow other
      cases a <;> cases b <;>
        simp only [unsigned_cons_true, unsigned_cons_false, sizes] at leftBound value <;>
        first | exact (ih sizes (by omega)) ▸ rfl | omega

theorem unsigned_complement (bits : Bits) :
    unsigned (bits.map Bool.not) + unsigned bits + 1 = 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons b bits ih =>
    cases b <;>
      simp only [List.map_cons, Bool.not_false, Bool.not_true, unsigned_cons_false,
        unsigned_cons_true, List.length_map, List.length_cons, Nat.pow_succ] <;> omega

theorem unsigned_complement_lt {v w : Bits} (sameWidth : v.length = w.length)
    (increases : unsigned v < unsigned w) :
    unsigned (w.map Bool.not) < unsigned (v.map Bool.not) := by
  have hv := unsigned_complement v
  have hw := unsigned_complement w
  rw [sameWidth] at hv
  omega

end TFNP.LocalOpt
