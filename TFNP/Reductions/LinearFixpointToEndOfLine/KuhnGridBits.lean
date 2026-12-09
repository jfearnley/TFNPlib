module

public import TFNP.Data.BitSlotEncoding
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnGridWords

/-!
# Binary wires for grid circuits

Grid algorithms use keys with natural coordinates. At the circuit
boundary each natural slot occupies a fixed-width block of wires.
Only canonical encodings of chamber cells take part in the path.
-/

namespace TFNP.Kuhn

@[expose] public section

def GridCell.bits {height : Nat} {side : Int} (width : Nat) (cell : GridCell height side) : List Bool :=
  encodeSlots width (cell.key.slots height)

@[simp] theorem GridCell.bits_length {height : Nat} {side : Int} (width : Nat) (cell : GridCell height side) :
    (cell.bits width).length = (2*height+1)*width := by
  simp only [bits, encodeSlots_length, cell.slots_length]

@[simp] theorem GridCell.start_bits (height : Nat) (side : Int) (width : Nat) :
    (GridCell.start height side).bits width = List.replicate ((2*height+1)*width) false := by
  rw [bits, start_slots, encodeSlots_zero]

def decodeGridBits (height : Nat) (side : Int) (width : Nat) (bits : List Bool) : Option (GridCell height side) :=
  let key := GridKey.fromSlots height (decodeSlots width (2*height+1) bits)
  match key.decode height side with
  | none => none
  | some cell => if cell.bits width == bits then some cell else none

theorem GridCell.decode_bits {height : Nat} {side : Int} (width : Nat) (cell : GridCell height side)
    (dimensionFits : height < 2^width) (sideFits : side ≤ (2 : Int)^width) :
    decodeGridBits height side width (cell.bits width) = some cell := by
  have valuesFit (slot : Nat) (h : slot ∈ cell.key.slots height) : slot < 2^width := by
    rcases cell.slot_bound slot h with hdim | hside
    · exact hdim.trans_lt dimensionFits
    · have lt := hside.trans_le sideFits
      exact_mod_cast lt
  have slots := decodeSlots_encodeSlots width _ valuesFit
  rw [cell.slots_length] at slots
  unfold decodeGridBits GridCell.bits
  simp only [slots, cell.fromSlots_key, cell.decode_key, beq_self_eq_true, ↓reduceIte]

theorem bits_of_decodeGridBits {height : Nat} {side : Int} {width : Nat} {bits : List Bool}
    {cell : GridCell height side} (found : decodeGridBits height side width bits = some cell) :
    cell.bits width = bits := by
  unfold decodeGridBits at found
  dsimp only at found
  split at found
  · cases found
  · split at found
    · rename_i candidate _ accepted
      have same := Option.some.inj found
      subst cell
      exact beq_iff_eq.mp accepted
    · cases found

def stepGridBits {height : Nat} {side : Int} (family : ColorFamily height side) (sidePositive : 0 < side)
    (width : Nat) (wires : List Bool) (outgoing : Bool) : List Bool :=
  match decodeGridBits height side width wires with
  | none => wires
  | some cell => (cell.step family sidePositive outgoing).bits width

theorem GridCell.step_bits {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (width : Nat) (dimensionFits : height < 2^width)
    (sideFits : side ≤ (2 : Int)^width) (cell : GridCell height side) (outgoing : Bool) :
    stepGridBits family sidePositive width (cell.bits width) outgoing =
      (cell.step family sidePositive outgoing).bits width := by
  rw [stepGridBits, cell.decode_bits width dimensionFits sideFits]

theorem stepGridBits_length {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (width : Nat) (wires : List Bool) (outgoing : Bool) :
    (stepGridBits family sidePositive width wires outgoing).length = wires.length := by
  unfold stepGridBits
  split
  · rfl
  · rename_i cell success
    rw [← bits_of_decodeGridBits success, GridCell.bits_length, GridCell.bits_length]

theorem stepGridBits_start {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (width : Nat) (dimensionFits : height < 2^width) (sideFits : side ≤ (2 : Int)^width)
    (dimension : 0 < height) :
    let zero := List.replicate ((2*height+1)*width) false
    stepGridBits family sidePositive width zero false = zero ∧
      stepGridBits family sidePositive width zero true ≠ zero := by
  let source := GridCell.start height side
  obtain ⟨pred, succ⟩ := GridCell.start_step family sidePositive dimension
  dsimp only
  rw [← GridCell.start_bits height side width]
  rw [source.step_bits family sidePositive width dimensionFits sideFits false,
    source.step_bits family sidePositive width dimensionFits sideFits true, pred]
  refine ⟨rfl, fun same => succ ?_⟩
  have recovery := congrArg (decodeGridBits height side width) same
  rw [GridCell.decode_bits _ _ dimensionFits sideFits, GridCell.decode_bits _ _ dimensionFits sideFits] at recovery
  exact Option.some.inj recovery

theorem stepGridBits_break {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (width : Nat) (dimensionFits : height < 2^width) (sideFits : side ≤ (2 : Int)^width)
    (wires : List Bool) (outgoing : Bool) (notStart : wires ≠ List.replicate ((2*height+1)*width) false)
    (broken : stepGridBits family sidePositive width (stepGridBits family sidePositive width wires outgoing)
      (!outgoing) ≠ wires) :
    ∃ cell, decodeGridBits height side width wires = some cell ∧ cell ≠ GridCell.start height side ∧
      (cell.step family sidePositive outgoing).step family sidePositive (!outgoing) ≠ cell := by
  cases decoded : decodeGridBits height side width wires with
  | none => exact False.elim (broken (by simp only [stepGridBits, decoded]))
  | some cell =>
    have representation := bits_of_decodeGridBits decoded
    have other : cell ≠ GridCell.start height side := by
      intro equal
      exact notStart (representation.symm.trans (equal ▸ GridCell.start_bits height side width))
    refine ⟨cell,rfl,other,fun back => broken ?_⟩
    rw [← representation, GridCell.step_bits family sidePositive width dimensionFits sideFits,
      GridCell.step_bits family sidePositive width dimensionFits sideFits, back]

end

end TFNP.Kuhn
