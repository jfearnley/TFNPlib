module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnGridKey

/-!
# Fixed-length natural slots for grid keys

The first slot gives the dimension. The corner and permutation use
two blocks of the maximum dimension, padded with zero. Thus the
distinguished zero-dimensional key has an all-zero representation.
-/

namespace TFNP.Kuhn

@[expose] public section

def GridKey.pad (height : Nat) (values : List Nat) : List Nat :=
  values ++ List.replicate (height-values.length) 0

theorem GridKey.pad_length (height : Nat) (values : List Nat) (bound : values.length ≤ height) :
    (GridKey.pad height values).length = height := by
  simp [GridKey.pad, Nat.add_sub_of_le bound]

theorem GridKey.take_pad (height : Nat) (values : List Nat) :
    (GridKey.pad height values).take values.length = values := by
  simp [GridKey.pad]

def GridKey.slots (height : Nat) (key : GridKey) : List Nat :=
  key.origin.length :: (pad height key.origin ++ pad height key.order)

def GridKey.fromSlots (height : Nat) (slots : List Nat) : GridKey :=
  let d := slots.headD 0
  ⟨slots.tail.take d, (slots.tail.drop height).take d⟩

theorem GridKey.slots_length (height : Nat) (key : GridKey)
    (cornerFits : key.origin.length ≤ height) (orderFits : key.order.length ≤ height) :
    (key.slots height).length = 2*height+1 := by
  simp only [slots, List.length_cons, List.length_append, pad_length _ _ cornerFits, pad_length _ _ orderFits]
  omega

theorem GridKey.fromSlots_slots (height : Nat) (key : GridKey)
    (fits : key.origin.length ≤ height) (sameLength : key.order.length = key.origin.length) :
    fromSlots height (key.slots height) = key := by
  have padded := pad_length height key.origin fits
  have takeOrigin :
      (pad height key.origin ++ pad height key.order).take key.origin.length = key.origin := by
    rw [List.take_append_of_le_length (by rw [padded]; exact fits), take_pad]
  have dropOrder :
      ((pad height key.origin ++ pad height key.order).drop height).take key.origin.length = key.order := by
    have dropped : (pad height key.origin ++ pad height key.order).drop height = pad height key.order := by
      calc
        _ = (pad height key.origin ++ pad height key.order).drop (pad height key.origin).length :=
          congrArg (fun size => (pad height key.origin ++ pad height key.order).drop size) padded.symm
        _ = _ := List.drop_left ..
    rw [dropped, ← sameLength, take_pad]
  cases key with
  | mk corner order =>
    exact congrArg₂ GridKey.mk takeOrigin dropOrder

@[simp] theorem GridCell.key_order_length {height : Nat} {side : Int} (cell : GridCell height side) :
    cell.key.order.length = cell.dimension := List.length_ofFn

@[simp] theorem GridCell.key_origin_length {height : Nat} {side : Int} (cell : GridCell height side) :
    cell.key.origin.length = cell.dimension := List.length_ofFn

@[simp] theorem GridCell.slots_length {height : Nat} {side : Int} (cell : GridCell height side) :
    (cell.key.slots height).length = 2*height+1 :=
  GridKey.slots_length _ _ (cell.key_origin_length.symm ▸ cell.bound) (cell.key_order_length.symm ▸ cell.bound)

@[simp] theorem GridCell.fromSlots_key {height : Nat} {side : Int} (cell : GridCell height side) :
    GridKey.fromSlots height (cell.key.slots height) = cell.key :=
  GridKey.fromSlots_slots _ _ (cell.key_origin_length.symm ▸ cell.bound)
    (cell.key_order_length.trans cell.key_origin_length.symm)

theorem GridCell.start_slots (height : Nat) (side : Int) :
    (GridCell.start height side).key.slots height = List.replicate (2*height+1) 0 := by
  simp only [GridKey.slots, GridKey.pad, GridCell.start, GridCell.key, List.ofFn_zero,
    List.length_nil, Nat.sub_zero, List.nil_append]
  rw [← List.replicate_add, show 2*height+1 = (height+height)+1 by omega, List.replicate_succ]

theorem GridCell.slot_bound {height : Nat} {side : Int} (cell : GridCell height side)
    (slot : Nat) (member : slot ∈ cell.key.slots height) :
    slot ≤ height ∨ (slot : Int) < side := by
  simp only [GridKey.slots, List.mem_cons, List.mem_append, GridKey.pad] at member
  rcases member with first | corners | axes
  · exact .inl (first ▸ (cell.key_origin_length.symm ▸ cell.bound))
  · rcases corners with origin | padding
    · obtain ⟨i, value⟩ := List.mem_ofFn.mp origin
      have lower := cell.domain.lower i
      have upper := cell.domain.upper i
      exact .inr (by rw [← value, Int.toNat_of_nonneg lower]; exact upper)
    · exact .inl ((List.eq_of_mem_replicate padding) ▸ Nat.zero_le height)
  · rcases axes with order | padding
    · obtain ⟨i, index⟩ := List.mem_ofFn.mp order
      exact .inl (index ▸ (cell.simplex.order i).isLt.le.trans cell.bound)
    · exact .inl ((List.eq_of_mem_replicate padding) ▸ Nat.zero_le height)

end

end TFNP.Kuhn
