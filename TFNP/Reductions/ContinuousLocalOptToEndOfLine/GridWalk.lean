import TFNP.Problems.EndOfLine
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.SampledCell
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnGridBits

/-! # Oriented EndOfLine geometry for the continuous grid -/

namespace TFNP.ContinuousLocalOpt

open Kuhn

def displacementSlotWidth (d : InstanceData) : Nat := (displacementGridTicks d).length

def displacementWireWidth (d : InstanceData) : Nat := 7*displacementSlotWidth d

theorem displacementSlot_dimension_fits (d : InstanceData) : 3 < 2^displacementSlotWidth d := by
  have fit := displacementGridTicks_fits d
  have pos := displacementMesh_pos d
  exact (show 3 ≤ 3*displacementMesh d by omega).trans_lt fit

theorem displacementSlot_side_fits (d : InstanceData) : displacementSide d ≤ (2 : Int)^displacementSlotWidth d := by
  change 3*(displacementMesh d : Int) ≤ _
  exact_mod_cast (displacementGridTicks_fits d).le

def displacementStep (d : InstanceData) (wires : Bits) (outgoing : Bool) : Bits :=
  stepGridBits (displacementFamily d) (displacementSide_pos d) (displacementSlotWidth d) wires outgoing

theorem displacementStep_length (d : InstanceData) (wires : Bits) (outgoing : Bool) :
    (displacementStep d wires outgoing).length = wires.length := stepGridBits_length ..

theorem displacementStep_source (d : InstanceData) :
    let zero := List.replicate (displacementWireWidth d) false
    displacementStep d zero false = zero ∧ displacementStep d zero true ≠ zero :=
  stepGridBits_start (displacementFamily d) (displacementSide_pos d) (displacementSlotWidth d)
    (displacementSlot_dimension_fits d) (displacementSlot_side_fits d) (by decide)

theorem displacementStep_source_back (d : InstanceData) :
    let zero := List.replicate (displacementWireWidth d) false
    displacementStep d (displacementStep d zero true) false = zero := by
  let family := displacementFamily d
  let positive := displacementSide_pos d
  let width := displacementSlotWidth d
  let source := GridCell.start 3 (displacementSide d)
  have fitHeight := displacementSlot_dimension_fits d
  have fitSide := displacementSlot_side_fits d
  change stepGridBits family positive width (stepGridBits family positive width _ true) false = _
  rw [show List.replicate (displacementWireWidth d) false = source.bits width from
    (GridCell.start_bits 3 (displacementSide d) width).symm]
  rw [source.step_bits family positive width fitHeight fitSide,
    GridCell.step_bits family positive width fitHeight fitSide]
  exact congrArg (GridCell.bits width)
    (source.step_back_of_port family positive true .up (GridCell.start_outgoing family (by decide)))

theorem displacementStep_colored (d : InstanceData) (wires : Bits) (outgoing : Bool)
    (notStart : wires ≠ List.replicate (displacementWireWidth d) false)
    (broken : displacementStep d (displacementStep d wires outgoing) (!outgoing) ≠ wires) :
    ∃ cell : GridCell 3 (displacementSide d),
      decodeGridBits 3 (displacementSide d) (displacementSlotWidth d) wires = some cell ∧
      cell.dimension = 3 ∧ (cell.simplex.labels ((displacementFamily d).color cell.dimension cell.bound)).Panchromatic := by
  obtain ⟨cell,decoded,other,fail⟩ := stepGridBits_break (displacementFamily d) (displacementSide_pos d)
    (displacementSlotWidth d) (displacementSlot_dimension_fits d) (displacementSlot_side_fits d)
    wires outgoing notStart broken
  exact ⟨cell,decoded,cell.break_is_full (displacementFamily d) (displacementSide_pos d) outgoing other fail⟩

end TFNP.ContinuousLocalOpt
