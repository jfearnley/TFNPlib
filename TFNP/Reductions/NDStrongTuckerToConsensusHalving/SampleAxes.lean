import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Recovery

/-! # The sample enumeration uses explicit ticks for every loop -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

private def copyTicks (axes : List Nat) : List Unit := axes.flatMap (fun _ => [(), (), ()])

private def columnTicks (axes : List Nat) : List Unit :=
  let oddAxes := if axes.length % 2 == 0 then 0 :: axes else axes
  oddAxes.flatMap (fun _ => [(), (), (), (), (), (), ()])

private def axisIndices {α : Type} (axes : List α) : List Nat := axes.zipIdx.map Prod.snd

def samplesOnAxes (x : Instance) (layout : Layout) (cuts : List Rational) : List Bits :=
  let columns := axisIndices (columnTicks x.bounds)
  let rows := axisIndices x.bounds
  (axisIndices (copyTicks x.bounds)).map fun copy =>
    rows.flatMap fun row => columns.map fun column => layout.signAfter (layout.inputPosition copy row column) cuts

private theorem copyTicks_length (axes : List Nat) : (copyTicks axes).length = 3 * axes.length := by
  simp [copyTicks, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem columnTicks_length (axes : List Nat) : (columnTicks axes).length = 7 * rowResolution axes.length := by
  have parity : axes.length % 2 ≤ 1 := by omega
  by_cases even : axes.length % 2 = 0
  · simp [columnTicks, rowResolution, even, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]
    omega
  · have odd : axes.length % 2 = 1 := by omega
    simp [columnTicks, rowResolution, odd, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem axisIndices_eq {α : Type} (xs : List α) : axisIndices xs = List.range xs.length := by
  simp only [axisIndices, List.zipIdx_map_snd, List.range_eq_range']

theorem samplesOnAxes_eq {x : Instance} {layout : Layout} (dimensions : layout.dimensions = x.bounds.length)
    (cuts : List Rational) : samplesOnAxes x layout cuts = layout.sampleCopies cuts := by
  simp only [samplesOnAxes, axisIndices_eq, copyTicks_length, columnTicks_length, Layout.sampleCopies,
    Layout.samples, Layout.sampleRow, Layout.copies, Layout.rowLength, dimensions]

end TFNP.NDStrongTucker
