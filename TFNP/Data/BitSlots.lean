import TFNP.Data.BitSlotEncoding
import PTime.Compile

/-!
# Fixed-width binary slots

The specification reads and writes fixed-width slots in little-endian
order. The certified programs use ordinary lists for the width and number
of slots so their loops are bounded by the input encoding.
-/

namespace TFNP.Kuhn

private def writeSlotCore : List Unit → Nat → List Bool
  | [], _ => []
  | _ :: width, value => (value % 2 == 1) :: writeSlotCore width (value/2)

def writeSlot (input : List Unit × Nat) : List Bool :=
  writeSlotCore input.1 input.2

theorem writeSlot_eq (width : List Unit) (value : Nat) :
    writeSlot (width,value) = encodeSlot width.length value := by
  induction width generalizing value with
  | nil => rfl
  | cons head rest ih =>
    simp only [writeSlot, writeSlotCore, List.length_cons, encodeSlot]
    exact congrArg _ (ih (value/2))

def readSlot (input : List Bool) : Nat :=
  input.reverse.foldl (fun n b => (if b then 1 else 0) + 2*n) 0

theorem readSlot_eq (input : List Bool) : readSlot input = decodeSlot input := by
  induction input with
  | nil => rfl
  | cons head tail ih =>
    simp only [readSlot, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      decodeSlot]
    rw [← readSlot, ih]

def writeSlots (input : List Unit × List Nat) : List Bool :=
  let (width,values) := input
  values.flatMap fun value => writeSlot (width,value)

theorem writeSlots_eq (width : List Unit) (values : List Nat) :
    writeSlots (width,values) = encodeSlots width.length values := by
  simp only [writeSlots, encodeSlots, writeSlot_eq]

def readSlots (input : List Unit × List Unit × List Bool) : List Nat :=
  let (width,count,bits) := input
  (List.range count.length).map fun i =>
    readSlot ((bits.drop (i*width.length)).take width.length)

private theorem decodeSlots_indexed (width count : Nat) (bits : List Bool) :
    decodeSlots width count bits =
      (List.range count).map (fun i => decodeSlot ((bits.drop (i*width)).take width)) := by
  induction count generalizing bits with
  | zero => rfl
  | succ count ih =>
    rw [decodeSlots, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, Nat.zero_mul, List.drop_zero,
      List.drop_drop, Nat.succ_mul, Nat.add_comm]

theorem readSlots_eq (width count : List Unit) (bits : List Bool) :
    readSlots (width,count,bits) = decodeSlots width.length count.length bits := by
  simp only [readSlots, decodeSlots_indexed, readSlot_eq]

ptime_compile writeSlot
ptime_compile readSlot
ptime_compile writeSlots
ptime_compile readSlots

end TFNP.Kuhn
