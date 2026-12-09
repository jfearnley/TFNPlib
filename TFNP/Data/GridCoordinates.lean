import TFNP.Data.Circuit.Unsigned
import TFNP.Data.BinaryMagnitude
import TFNP.Data.BitSlots

/-! # Fixed-width unsigned coordinate fields for succinct rectangular grids -/

namespace TFNP.GridCoordinates

open PTime.Encoding
open LinearSystem (magnitudeWidth)

def slotTicks (bounds : List Nat) : List Unit :=
  bounds.foldl (fun ticks b =>
    let other := magnitudeWidth b
    if ticks.length < other.length then other else ticks) [()]

theorem slotTicks_length (bounds : List Nat) : (slotTicks bounds).length =
    bounds.foldl (fun width b => max width (magnitudeWidth b).length) 1 := by
  have fold (xs : List Nat) (start : List Unit) :
      (xs.foldl (fun ticks b =>
        let other := magnitudeWidth b
        if ticks.length < other.length then other else ticks) start).length =
      xs.foldl (fun width b => max width (magnitudeWidth b).length) start.length := by
    induction xs generalizing start with
    | nil => rfl
    | cons b rest ih =>
      simp only [List.foldl_cons, ih]
      by_cases longer : start.length < (magnitudeWidth b).length
      · simp [longer, max_eq_right longer.le]
      · simp [longer, max_eq_left (le_of_not_gt longer)]
  exact fold bounds [()]

theorem bound_fits {bounds : List Nat} {b : Nat} (present : b ∈ bounds) : b < 2 ^ (slotTicks bounds).length := by
  have width (xs : List Nat) (start : Nat) :
      start ≤ xs.foldl (fun w k => max w (magnitudeWidth k).length) start := by
    induction xs generalizing start with
    | nil => rfl
    | cons _ _ ih => exact (le_max_left _ _).trans (ih _)
  have each (xs : List Nat) (start : Nat) (h : b ∈ xs) :
      (magnitudeWidth b).length ≤ xs.foldl (fun w k => max w (magnitudeWidth k).length) start := by
    induction xs generalizing start with
    | nil => simp at h
    | cons k rest ih =>
      obtain rfl | later := List.mem_cons.mp h
      · exact (le_max_right _ _).trans (width rest _)
      · exact ih _ later
  rw [slotTicks_length]
  exact (LinearSystem.magnitudeWidth_spec b).trans_le (Nat.pow_le_pow_right (by decide) (each bounds 1 present))

def encode (width : List Unit) (values : List Nat) : Bits :=
  values.flatMap fun k => (Kuhn.writeSlot (width, k)).reverse

def decode (width count : Nat) (bits : Bits) : List Nat :=
  (List.range count).map fun i => LocalOpt.unsigned ((bits.drop (i * width)).take width)

theorem encode_length (width : List Unit) (values : List Nat) :
    (encode width values).length = values.length * width.length := by
  simp only [encode, Kuhn.writeSlot_eq, List.length_flatMap, List.length_reverse, Kuhn.encodeSlot_length]
  simp [List.map_const', List.sum_replicate]

@[simp] theorem decode_length (width count : Nat) (bits : Bits) : (decode width count bits).length = count := by
  simp [decode]

theorem unsigned_reverse (bits : Bits) : LocalOpt.unsigned bits.reverse = Kuhn.decodeSlot bits := by
  calc
    LocalOpt.unsigned bits.reverse = Kuhn.readSlot bits := by
      unfold LocalOpt.unsigned Kuhn.readSlot
      apply congrArg (fun f : Nat → Bool → Nat => bits.reverse.foldl f 0)
      funext n b
      exact Nat.add_comm _ _
    _ = Kuhn.decodeSlot bits := Kuhn.readSlot_eq bits

theorem decode_succ (width count : Nat) (bits : Bits) :
    decode width (count+1) bits = LocalOpt.unsigned (bits.take width) :: decode width count (bits.drop width) := by
  simp only [decode, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.zero_mul, List.drop_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Nat.succ_mul, Nat.add_comm (i * width), ← List.drop_drop]

theorem decode_encode (width : List Unit) (values : List Nat)
    (fits : ∀ k ∈ values, k < 2 ^ width.length) : decode width.length values.length (encode width values) = values := by
  induction values with
  | nil => rfl
  | cons k rest ih =>
    let head := (Kuhn.writeSlot (width, k)).reverse
    have length : head.length = width.length := by simp [head, Kuhn.writeSlot_eq]
    have first : LocalOpt.unsigned head = k := by
      simp only [head, unsigned_reverse, Kuhn.writeSlot_eq]
      exact Kuhn.decodeSlot_encodeSlot _ _ (fits _ (by simp))
    have later := ih (fun _ present => fits _ (List.mem_cons_of_mem _ present))
    change decode width.length (rest.length+1) (head ++ encode width rest) = k :: rest
    rw [decode_succ, List.take_left' length, List.drop_left' length, first, later]

private theorem encodeSlot_decodeSlot (bits : Bits) : Kuhn.encodeSlot bits.length (Kuhn.decodeSlot bits) = bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    have even : (2 * Kuhn.decodeSlot bits) % 2 = 0 := by omega
    have half : (1 + 2 * Kuhn.decodeSlot bits) / 2 = Kuhn.decodeSlot bits := by omega
    have odd : (1 + 2 * Kuhn.decodeSlot bits) % 2 = 1 := by omega
    cases bit <;> simp [Kuhn.encodeSlot, Kuhn.decodeSlot, even, half, odd, ih]

theorem encode_decode (width : List Unit) (count : Nat) (bits : Bits)
    (fits : bits.length = count * width.length) : encode width (decode width.length count bits) = bits := by
  induction count generalizing bits with
  | zero =>
    have empty : bits = [] := List.length_eq_zero_iff.mp (by simpa using fits)
    subst bits
    rfl
  | succ count ih =>
    rw [decode_succ]
    let head := bits.take width.length
    let tail := bits.drop width.length
    have plen : head.length = width.length := by
      rw [List.length_take, fits, Nat.succ_mul]
      omega
    have slen : tail.length = count * width.length := by
      rw [List.length_drop, fits, Nat.succ_mul]
      omega
    have numeric : LocalOpt.unsigned head = Kuhn.decodeSlot head.reverse := by
      rw [← unsigned_reverse, List.reverse_reverse]
    have reversedWidth : head.reverse.length = width.length := by simpa using plen
    have restored : (Kuhn.writeSlot (width, LocalOpt.unsigned head)).reverse = head := by
      rw [Kuhn.writeSlot_eq, numeric, ← reversedWidth, encodeSlot_decodeSlot, List.reverse_reverse]
    change (Kuhn.writeSlot (width, LocalOpt.unsigned head)).reverse ++ encode width (decode width.length count tail) = bits
    rw [restored, ih tail slen]
    exact List.take_append_drop _ _

end TFNP.GridCoordinates
