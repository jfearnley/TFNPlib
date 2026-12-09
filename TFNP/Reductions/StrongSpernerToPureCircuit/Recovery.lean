import TFNP.Reductions.StrongSpernerToPureCircuit.PurificationCircuit

/-!
# Recovering points from purification wires

Read the leaf values once from the assignment. Retain columns with only
pure values and count ones on each axis to decode the unary coordinates.
The point extractor then keeps one point of each sign on each axis.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Lemma 3.6 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.StrongSpernerToPureCircuit

open PureCircuit StrongSperner

private def axisLeaves (x : StrongSperner.Instance) (assignment : List Value) (axis : Nat) : List (List Value) :=
  (List.range (coordWidth x)).map fun i =>
    (rootLeafWires x (coordWidth x * axis + i)).map (Gate.read assignment)

/-- Decode every column containing only pure bits. -/
def recoverCandidates (input : StrongSperner.Instance × List Value) : List Point :=
  let (x, assignment) := input
  let axes := (List.range x.axes.length).map (axisLeaves x assignment)
  let leaves := axes.flatten
  let pure := (List.range (copyCount x)).filter fun k =>
    !leaves.any (fun row => Gate.read row k == .indeterminate)
  pure.map fun k => axes.map fun axis => List.replicate (axis.countP (fun row => Gate.read row k == .one)) ()

private theorem axisLeaves_agree (x : StrongSperner.Instance) (assignment : List Value) (i : Nat) :
    axisLeaves x assignment i = (axisRoots x assignment i).map PurificationTree.leaves := by
  simp only [axisLeaves, axisRoots, List.map_map, Function.comp_def, traceRoot_leaf_reads]

private theorem assignmentLeaves_agree (x : StrongSperner.Instance) (assignment : List Value) (axes : List AxisTrace)
    (dimension : axes.length = x.axes.length)
    (wired : ∀ i (hi : i < axes.length), axes[i].roots = axisRoots x assignment i) :
    (List.range x.axes.length).map (axisLeaves x assignment) = axes.map (fun a => a.roots.map PurificationTree.leaves) := by
  apply List.ext_getElem
  · simp [dimension]
  · intro i hi hj
    have inside : i < axes.length := by simpa only [List.length_map] using hj
    simp only [List.getElem_map, List.getElem_range, wired i inside, axisLeaves_agree]

private theorem leaves_impure (axes : List AxisTrace) (k : Nat) :
    ((axes.map (fun a => a.roots.map PurificationTree.leaves)).flatten.any
      (fun row => Gate.read row k == Value.indeterminate)) = impureColumn axes k := by
  induction axes with
  | nil => rfl
  | cons axis axes ih =>
    simp only [List.map_cons, List.flatten_cons, List.any_append, List.any_map, Function.comp_def, ih,
      impureColumn, List.flatMap_cons]

private theorem leaves_point (axes : List AxisTrace) (k : Nat) :
    (axes.map (fun a => a.roots.map PurificationTree.leaves)).map
      (fun axis => List.replicate (axis.countP (fun row => Gate.read row k == Value.one)) ()) =
      candidatePoint axes k := by
  simp only [candidatePoint, columnPoint, List.map_map, PurificationTree.columnOnes,
    List.countP_map, Function.comp_def]

theorem recoverCandidates_agree (x : StrongSperner.Instance) (assignment : List Value) (axes : List AxisTrace)
    (dimension : axes.length = x.axes.length)
    (wired : ∀ i (hi : i < axes.length), axes[i].roots = axisRoots x assignment i) :
    recoverCandidates (x, assignment) = (goodColumns x axes).map (candidatePoint axes) := by
  unfold recoverCandidates goodColumns
  dsimp only
  rw [assignmentLeaves_agree x assignment axes dimension wired]
  simp only [leaves_impure, leaves_point]

theorem recovered_witness (x : StrongSperner.Instance) (assignment : List Value) (axes : List AxisTrace)
    (valid : x.valid = true) (dimension : axes.length = x.axes.length)
    (wired : ∀ i (hi : i < axes.length), axes[i].roots = axisRoots x assignment i)
    (checked : ∀ a ∈ axes, a.Checked x) (labels : LabelsCorrect x axes) :
    StrongSperner.IsSolution x (.points (trimPoints (x, recoverCandidates (x, assignment)))) := by
  rw [recoverCandidates_agree x assignment axes dimension wired]
  exact feedback_witness x axes valid dimension checked labels

ptime_compile recoverCandidates

end TFNP.StrongSpernerToPureCircuit
