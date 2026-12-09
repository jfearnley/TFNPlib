module

public import Mathlib.Tactic

/-! # Fixed-width little-endian slots and their roundtrip laws -/

namespace TFNP.Kuhn

@[expose] public section

def encodeSlot : Nat → Nat → List Bool
  | 0, _ => []
  | width+1, value => (value % 2 == 1) :: encodeSlot width (value / 2)

def decodeSlot : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * decodeSlot rest

@[simp] theorem encodeSlot_length (width value : Nat) : (encodeSlot width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp only [encodeSlot, List.length_cons, ih]

theorem decodeSlot_encodeSlot (width value : Nat) (fits : value < 2^width) :
    decodeSlot (encodeSlot width value) = value := by
  induction width generalizing value with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at fits
    exact fits.symm
  | succ width ih =>
    have half : value / 2 < 2^width := by
      rw [pow_succ] at fits
      omega
    rw [encodeSlot, decodeSlot, ih _ half]
    by_cases one : value % 2 = 1
    · simp only [one, beq_self_eq_true, ↓reduceIte]
      omega
    · simp only [beq_iff_eq, one, ↓reduceIte]
      omega

@[simp] theorem encodeSlot_zero (width : Nat) : encodeSlot width 0 = List.replicate width false := by
  induction width with
  | zero => rfl
  | succ width ih => simp only [encodeSlot, Nat.zero_mod, Nat.zero_div, Nat.reduceBEq, ih, List.replicate_succ]

def encodeSlots (width : Nat) (values : List Nat) : List Bool := values.flatMap (encodeSlot width)

def decodeSlots (width : Nat) : Nat → List Bool → List Nat
  | 0, _ => []
  | count+1, wires => decodeSlot (wires.take width) :: decodeSlots width count (wires.drop width)

@[simp] theorem encodeSlots_length (width : Nat) (values : List Nat) :
    (encodeSlots width values).length = values.length * width := by
  induction values with
  | nil => simp [encodeSlots]
  | cons value values ih => simp [encodeSlots, Nat.add_mul, Nat.add_comm]

theorem decodeSlots_encodeSlots (width : Nat) (values : List Nat)
    (fits : ∀ value ∈ values, value < 2^width) :
    decodeSlots width values.length (encodeSlots width values) = values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    simp only [encodeSlots, List.flatMap_cons, List.length_cons, decodeSlots]
    have take : (encodeSlot width value ++ values.flatMap (encodeSlot width)).take width =
        encodeSlot width value := by
      simpa only [encodeSlot_length] using
        (List.take_left (l₁ := encodeSlot width value) (l₂ := values.flatMap (encodeSlot width)))
    have drop : (encodeSlot width value ++ values.flatMap (encodeSlot width)).drop width =
        values.flatMap (encodeSlot width) := by
      simpa only [encodeSlot_length] using
        (List.drop_left (l₁ := encodeSlot width value) (l₂ := values.flatMap (encodeSlot width)))
    rw [take, drop, decodeSlot_encodeSlot _ _ (fits _ (List.mem_cons_self ..))]
    exact congrArg (value :: ·) (ih (fun v h => fits v (List.mem_cons_of_mem _ h)))

theorem encodeSlots_zero (width count : Nat) :
    encodeSlots width (List.replicate count 0) = List.replicate (count*width) false := by
  induction count with
  | zero => simp [encodeSlots]
  | succ count ih =>
    simp only [List.replicate_succ, encodeSlots, List.flatMap_cons, encodeSlot_zero] at ih ⊢
    rw [ih, ← List.replicate_add, Nat.add_mul, Nat.one_mul, Nat.add_comm width]

end

end TFNP.Kuhn
