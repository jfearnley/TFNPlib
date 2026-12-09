import TFNP.Problems.KuhnSperner.Semantics
import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyStep
import TFNP.Reductions.LinearFixpointToEndOfLine.GridLabelsProgram

/-! # Succinct, oriented facet moves for the discrete Sperner problem -/

namespace TFNP.KuhnSperner

open Kuhn LinearFixpoint

def cellColor (input : Instance × GridKey × Nat) : Nat :=
  let (x,key,k) := input
  let padding := (x.axes.take (x.axes.length - key.origin.length)).map fun _ => 0
  color (x, padding ++ keyVertexWeights (key.origin, key.order, k))

def cellColors (x : Instance) (key : GridKey) : List Nat :=
  (List.range (key.origin.length + 1)).map (fun k => cellColor (x,key,k))

theorem cellColor_correct (x : Instance) (positive : 0 < x.side) (cell : GridCell x.axes.length x.side)
    (k : Fin (cell.dimension + 1)) :
    cellColor (x,cell.key,k.val) = ((x.colorFamily positive).color cell.dimension cell.bound (cell.simplex.vertex k)).val := by
  let family := x.colorFamily positive
  let label := fun weights => color (x, weights)
  have top (point : Fin x.axes.length → Int) (_ : InOrderedSimplex x.side point) :
      label (gridWeightList point) = (family.color x.axes.length (le_refl _) point).val := by
    rw [show family.color x.axes.length (le_refl _) = x.pointColor positive from ColorFamily.fromColor_top ..]
    rfl
  have padding : ((x.axes.take (x.axes.length - cell.key.origin.length)).map fun _ : Unit => (0 : Nat)) =
      List.replicate (x.axes.length - cell.dimension) 0 := by
    change ((x.axes.take (x.axes.length - cell.key.origin.length)).map (Function.const Unit 0)) = _
    rw [List.map_const, List.length_take, Nat.min_eq_left (Nat.sub_le ..),
      show cell.key.origin.length = cell.dimension from List.length_ofFn]
  unfold cellColor
  dsimp only
  rw [padding, cell.keyVertexWeights_correct]
  apply evalPaddedColor family (show (0 : Int) ≤ x.side by omega) label top
    _ _ (Nat.add_sub_of_le cell.bound)
  exact (cell.simplex.inChamber_iff x.side).mp cell.domain k

theorem cellColors_correct (x : Instance) (positive : 0 < x.side) (cell : GridCell x.axes.length x.side) :
    cellColors x cell.key =
      List.ofFn (fun i => (cell.simplex.labels ((x.colorFamily positive).color cell.dimension cell.bound) i).val) := by
  apply List.ext_getElem
  · simp only [cellColors, List.length_map, List.length_range, GridCell.key, List.length_ofFn]
  · intro i h1 h2
    simp only [cellColors, List.getElem_map, List.getElem_range, List.getElem_ofFn, Simplex.labels]
    exact cellColor_correct x positive cell ⟨i, by simpa only [List.length_ofFn] using h2⟩

abbrev TransitionInput := Instance × Bool × Bits

def transition (input : TransitionInput) : Bits :=
  let (x, outgoing, wires) := input
  let key := unpackKey (x.axes, x.slots, wires)
  if packKey (x.axes, x.slots, key) == wires && GridKey.check (key, x.axes.length, x.side) then
    let next := GridKey.stepFromLabels (key, x.axes.length, x.side, outgoing, cellColors x key)
    packKey (x.axes, x.slots, next)
  else wires

theorem transition_correct (x : Instance) (positive : 0 < x.side) (outgoing : Bool) (wires : Bits) :
    transition (x, outgoing, wires) =
      stepGridBits (x.colorFamily positive) (show (0 : Int) < x.side by omega) x.slots.length wires outgoing := by
  let key := unpackKey (x.axes, x.slots, wires)
  let family := x.colorFamily positive
  have sidePositive : (0 : Int) < x.side := by omega
  have decode : decodeGridBits x.axes.length x.side x.slots.length wires =
      (key.decode x.axes.length x.side).filter (fun c => c.bits x.slots.length == wires) := by
    unfold decodeGridBits
    dsimp only
    rw [← unpackKey_eq]
    rw [← show key = unpackKey (x.axes, x.slots, wires) from rfl]
    cases key.decode x.axes.length x.side <;> simp only [Option.filter_none, Option.filter_some]
  change (if packKey (x.axes, x.slots, key) == wires && GridKey.check (key, x.axes.length, x.side) then
    packKey (x.axes, x.slots, GridKey.stepFromLabels (key, x.axes.length, x.side, outgoing, cellColors x key))
    else wires) = stepGridBits family sidePositive x.slots.length wires outgoing
  rw [stepGridBits, decode]
  have test := GridKey.check_spec key x.axes.length x.side
  cases found : key.decode x.axes.length x.side with
  | none =>
    have bad : GridKey.check (key, x.axes.length, x.side) = false := by
      apply Bool.eq_false_of_not_eq_true
      intro checked
      have impossible := test.mp checked
      rw [found] at impossible
      contradiction
    simp [bad]
  | some cell =>
    have good : GridKey.check (key, x.axes.length, x.side) = true := test.mpr (found ▸ rfl)
    have same := key.key_of_decode cell found
    have packed : packKey (x.axes, x.slots, key) = cell.bits x.slots.length := by
      rw [packKey_eq, ← same]
      rfl
    rw [packed]
    simp only [good, Bool.and_true, Option.filter_some]
    split
    · rw [← same, cellColors_correct x positive cell, cell.stepFromLabels_eq family sidePositive outgoing, packKey_eq]
      rfl
    · rfl

end TFNP.KuhnSperner
