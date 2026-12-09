import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyStep
import TFNP.Reductions.LinearFixpointToEndOfLine.GridLabelsProgram
import TFNP.Reductions.LinearFixpointToEndOfLine.GridSearch
import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram

/-!
# Oriented grid transitions on the actual wire representation

Validate the decoded key and require its canonical wire representation.
The color and port programs select the geometric move for every remaining
key.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit Kuhn

def gridTransitionProgram (input : Circuit × Bool × Bits) : Bits :=
  let (c,outgoing,wires) := input
  if c.inputs.isEmpty then wires
  else
    let (mesh,den,modulus) := scaleParameters c
    let width := gridTicks c
    let side := c.inputs.length*mesh
    let key := unpackKey (c.inputs,width,wires)
    if packKey (c.inputs,width,key) == wires && GridKey.check (key,c.inputs.length,side) then
      let colors := cellLabels (c,mesh,den,modulus,key)
      let next := GridKey.stepFromLabels (key,c.inputs.length,side,outgoing,colors)
      packKey (c.inputs,width,next)
    else wires

set_option maxHeartbeats 1500000 in
theorem gridTransitionProgram_eq (c : Circuit) (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (outgoing : Bool) (wires : Bits) :
    gridTransitionProgram (c,outgoing,wires) = gridTransition c wires outgoing := by
  let mesh := gridMesh c
  let den := traceScale c mesh
  let modulus := traceModulus c mesh
  let width := gridTicks c
  let height := c.inputs.length
  let side := height*mesh
  let key := unpackKey (c.inputs,width,wires)
  have side_eq : (side : Int) = gridSide c := Int.natCast_mul _ _
  have key_eq : key = GridKey.fromSlots height (decodeSlots (gridSlotWidth c) (2*height+1) wires) := by
    rw [show key = unpackKey (c.inputs,width,wires) from rfl, unpackKey_eq, gridTicks_length]
  unfold gridTransitionProgram gridTransition
  dsimp only
  by_cases positive : 0 < height
  · have nonempty : c.inputs.isEmpty = false := by
      apply Bool.eq_false_of_not_eq_true
      exact fun empty => (Nat.ne_of_gt positive) (List.isEmpty_iff_length_eq_zero.mp empty)
    rw [nonempty, scaleParameters_eq, dite_eq_left positive]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let family := gridColorFamily c positive
    let sidePositive := gridSide_positive c positive
    have equivalent (key : GridKey) :
        GridKey.check (key,height,side) = true ↔ (key.decode height (gridSide c)).isSome = true := by
      rw [← side_eq]
      exact GridKey.check_spec ..
    have next_eq {dimension : Nat} {domain : Int} (family : ColorFamily dimension domain)
        (positive : 0 < domain) (cell : GridCell dimension domain) (side : Nat)
        (side_eq : (side : Int) = domain) :
        GridKey.stepFromLabels
          (cell.key,dimension,side,outgoing,
            List.ofFn fun i => (cell.simplex.labels (family.color cell.dimension cell.bound) i).val) =
          (cell.step family positive outgoing).key := by
      subst domain
      exact cell.stepFromLabels_eq family positive outgoing
    change (if packKey (c.inputs,width,key) == wires && GridKey.check (key,height,side) then
      packKey (c.inputs,width,GridKey.stepFromLabels (key,height,side,outgoing,cellLabels (c,mesh,den,modulus,key)))
      else wires) = stepGridBits family sidePositive (gridSlotWidth c) wires outgoing
    have decode_eq : decodeGridBits height (gridSide c) (gridSlotWidth c) wires =
        ((key.decode height (gridSide c)).filter fun cell => cell.bits (gridSlotWidth c) == wires) := by
      unfold decodeGridBits
      dsimp only
      rw [← key_eq]
      cases key.decode height (gridSide c) <;> simp only [Option.filter_none, Option.filter_some]
    rw [stepGridBits, decode_eq]
    cases decoded : key.decode height (gridSide c) with
    | none =>
      have rejected : GridKey.check (key,height,side) = false := by
        cases checked : GridKey.check (key,height,side)
        · rfl
        · exact False.elim (by simpa only [decoded, Option.isSome_none, Bool.false_eq_true] using
            (equivalent key).mp checked)
      simp only [rejected, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.filter_none]
    | some cell =>
      have checked : GridKey.check (key,height,side) = true := by
        apply (equivalent key).mpr
        rw [decoded]
        rfl
      have keySeen := key.key_of_decode cell decoded
      have packed : packKey (c.inputs,width,key) = cell.bits (gridSlotWidth c) := by
        rw [packKey_eq, gridTicks_length, ← keySeen]
        rfl
      rw [packed]
      simp only [checked, Bool.and_true, Option.filter_some]
      split
      · rw [← keySeen, cellLabels_correct c positive valid linear cell,
          next_eq family sidePositive cell side side_eq, packKey_eq, gridTicks_length]
        rfl
      · rfl
  · have empty : c.inputs.isEmpty = true :=
      List.isEmpty_iff_length_eq_zero.mpr (Nat.eq_zero_of_not_pos positive)
    rw [empty, dite_eq_right positive]
    rfl

end TFNP.LinearFixpoint
