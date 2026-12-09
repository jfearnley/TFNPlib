import TFNP.Reductions.StrongSpernerToPureCircuit.PurificationCircuit
import TFNP.Reductions.StrongSpernerToPureCircuit.SortCircuit

/-!
# Sorting and feeding back one StrongSperner axis

Sort the vote wires. Copy each selected wire back to the corresponding
root of the axis. The COPY gates use fresh auxiliaries and produce each
reserved root exactly once.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §3.2, Steps 3–4 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.StrongSpernerToPureCircuit

open PureCircuit

private def selectedPin (x : StrongSperner.Instance) (pins : List Nat) (j : Nat) : Nat :=
  pins[impurityBudget x + selectionGap x * j]?.getD 0

private def copyAt (x : StrongSperner.Instance) (axis fresh : Nat) (pins : List Nat) (j : Nat) : List Gate :=
  copyGates (selectedPin x pins j) (fresh + 5 * j) (coordWidth x * axis + j)

private def feedbackGates (x : StrongSperner.Instance) (axis fresh : Nat) (pins : List Nat) : List Gate :=
  (List.range (coordWidth x)).flatMap (copyAt x axis fresh pins)

/-- Sort one axis's votes and close the back edges to its purification roots. -/
def closeAxis (x : StrongSperner.Instance) (axis fresh : Nat) (votes : List Nat) : SortBlock :=
  let sort := sortWires (fresh, votes)
  ⟨sort.next + 5 * coordWidth x, sort.gates ++ feedbackGates x axis sort.next sort.pins, sort.pins⟩

private theorem selected_index (x : StrongSperner.Instance) {j : Nat} (hj : j < coordWidth x) :
    impurityBudget x + selectionGap x * j < copyCount x := by
  have hm : impurityBudget x + selectionGap x * j ∈ selectionIndices x :=
    List.mem_range'.mpr ⟨j, hj, rfl⟩
  exact (selection_bounds x hm).2.trans_le (Nat.sub_le ..)

private theorem root_index (x : StrongSperner.Instance) {axis j : Nat} (ha : axis < x.axes.length)
    (hj : j < coordWidth x) : coordWidth x * axis + j < impurityBudget x := by
  have scale := Nat.mul_le_mul_left (coordWidth x) (Nat.succ_le_of_lt ha)
  rw [Nat.mul_succ, Nat.mul_comm (coordWidth x) x.axes.length] at scale
  unfold impurityBudget
  omega

private theorem root_value (x : StrongSperner.Instance) (values : List Value) (root : Nat) :
    (traceRoot x values root).value = Gate.read values root := by
  unfold traceRoot
  cases (List.replicate (forksPerRoot x) ()) <;> rfl

private theorem selected_reads (x : StrongSperner.Instance) (pins : List Nat) (values : List Value)
    (width : pins.length = copyCount x) {j : Nat} (hj : j < coordWidth x)
    (hRead : j < (selectSorted (pins.map (Gate.read values)) (impurityBudget x)
      (coordWidth x) (selectionGap x)).length) :
    (selectSorted (pins.map (Gate.read values)) (impurityBudget x) (coordWidth x) (selectionGap x))[j] =
      Gate.read values (selectedPin x pins j) := by
  have atPin : impurityBudget x + selectionGap x * j < pins.length := width.symm ▸ selected_index x hj
  simp only [selectSorted, List.getElem_map, List.getElem_range', Gate.read, selectedPin,
    List.getElem?_map, List.getElem?_eq_getElem atPin, Option.map_some, Option.getD_some]

theorem closeAxis_checked (x : StrongSperner.Instance) (axis fresh : Nat) (votes : List Nat)
    (values : List Value) (valid : x.valid = true) (ha : axis < x.axes.length)
    (ready : ∀ i ∈ votes, i < fresh) (unique : votes.Nodup) (width : votes.length = copyCount x)
    (purification : ∀ g ∈ purificationGates x, g.accepts values = true)
    (accepted : ∀ g ∈ (closeAxis x axis fresh votes).gates, g.accepts values = true) :
    AxisTrace.Checked x ⟨axisRoots x values axis, votes.map (Gate.read values),
      (closeAxis x axis fresh votes).pins.map (Gate.read values)⟩ := by
  let sort := sortWires (fresh, votes)
  have sortWiring : SortBlock.Wiring fresh votes sort := sortWires_wiring fresh votes ready unique
  have sortWidth := sortWiring.pinCount.trans width
  have sorts := sortWires_checked values fresh votes (fun g hg => accepted g (List.mem_append_left _ hg))
  refine ⟨axisRoots_length x values axis, axisRoots_checked x values axis ha valid purification,
    by simp [width], sorts, ?_⟩
  change List.Forall₂ Refines
    (selectSorted (sort.pins.map (Gate.read values)) (impurityBudget x) (coordWidth x) (selectionGap x))
    ((axisRoots x values axis).map PurificationTree.value)
  apply List.forall₂_of_length_eq_of_get
  · simp only [selectSorted, List.length_map, List.length_range', axisRoots_length]
  · intro j hSelected hRoot
    have hj : j < coordWidth x := by simpa only [selectSorted, List.length_map, List.length_range'] using hSelected
    have copyCorrect := copyGates_correct values (selectedPin x sort.pins j) (sort.next + 5 * j)
      (coordWidth x * axis + j) (fun g hg => accepted g (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hg⟩)))
    change Refines
      (selectSorted (sort.pins.map (Gate.read values)) (impurityBudget x) (coordWidth x) (selectionGap x))[j]
      ((axisRoots x values axis).map PurificationTree.value)[j]
    rw [selected_reads x sort.pins values sortWidth hj hSelected]
    simpa only [axisRoots, List.getElem_map, List.getElem_range, root_value] using copyCorrect

theorem closeAxis_wellFormed (x : StrongSperner.Instance) (axis fresh : Nat) (votes : List Nat)
    (ha : axis < x.axes.length) (space : impurityBudget x ≤ fresh)
    (ready : ∀ i ∈ votes, i < fresh) (unique : votes.Nodup) (width : votes.length = copyCount x) :
    ∀ g ∈ (closeAxis x axis fresh votes).gates, g.wellFormed (closeAxis x axis fresh votes).next = true := by
  let sort := sortWires (fresh, votes)
  have sortWiring : SortBlock.Wiring fresh votes sort := sortWires_wiring fresh votes ready unique
  have sortWidth := sortWiring.pinCount.trans width
  have rootsBelow := space.trans sortWiring.advances
  intro g hg
  change g ∈ sort.gates ++ feedbackGates x axis sort.next sort.pins at hg
  change g.wellFormed (sort.next + 5 * coordWidth x) = true
  rcases List.mem_append.mp hg with early | late
  · have localValid := sortWiring.valid g early
    simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at localValid ⊢
    exact ⟨fun i hi => (localValid.1 i hi).trans_le (Nat.le_add_right _ _), localValid.2⟩
  · obtain ⟨j, hj, member⟩ := List.mem_flatMap.mp late
    have bound : j < coordWidth x := List.mem_range.mp hj
    have selected := selected_index x bound
    have inWidth : impurityBudget x + selectionGap x * j < sort.pins.length := sortWidth.symm ▸ selected
    have pin := sortWiring.pinReady sort.pins[impurityBudget x + selectionGap x * j] (List.getElem_mem inWidth)
    have pinBound : selectedPin x sort.pins j < sort.next := by
      simpa only [selectedPin, List.getElem?_eq_getElem inWidth, Option.getD_some] using pin
    have rBound := (root_index x ha bound).trans_le rootsBelow
    refine copyGates_wellFormed (pinBound.trans_le (Nat.le_add_right _ _)) (by omega) (by omega) ?_ g member
    exact ⟨by omega, by omega⟩

theorem closeAxis_base (x : StrongSperner.Instance) (axis fresh : Nat) (votes : List Nat)
    (ready : ∀ i ∈ votes, i < fresh) (unique : votes.Nodup) :
    ∀ g ∈ (closeAxis x axis fresh votes).gates, g.baseGate = true := by
  intro g member
  rcases List.mem_append.mp member with sorted | feedback
  · exact (sortWires_wiring fresh votes ready unique).basis g sorted
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp feedback
    exact copyGates_base _ _ _ g hj

private theorem feedback_outputs_range (fresh root first count : Nat) :
    ((List.range' first count).flatMap (fun j => List.range' (fresh + 5 * j) 5 ++ [root + j])).Perm
      (List.range' (fresh + 5 * first) (5 * count) ++ List.range' (root + first) count) := by
  induction count generalizing first with
  | zero => simp
  | succ count ih =>
    let initial := fresh + 5 * first
    let reserved := root + first
    let block := List.range' initial 5
    let later := List.range' (initial + 5) (5 * count)
    let roots := List.range' (reserved + 1) count
    have tail := ih (first + 1)
    rw [show fresh + 5 * (first + 1) = initial + 5 by unfold initial; omega,
      show root + (first + 1) = reserved + 1 by unfold reserved; omega] at tail
    have paired : (block ++ (reserved :: (later ++ roots))).Perm
        ((block ++ later) ++ reserved :: roots) := by
      rw [List.append_assoc]
      exact List.perm_middle.symm.append_left block
    have join : block ++ later = List.range' initial (5 * (count + 1)) := by
      unfold block later
      rw [List.range'_append_1]
      congr 1
      omega
    rw [List.range'_succ (s := first), List.flatMap_cons,
      List.range'_succ (s := root + first) (n := count), List.append_assoc]
    change (block ++ reserved :: _).Perm _
    have firstStep := (List.Perm.cons reserved tail).append_left block
    rw [join] at paired
    exact firstStep.trans paired

theorem closeAxis_outputs (x : StrongSperner.Instance) (axis fresh : Nat) (votes : List Nat)
    (ready : ∀ i ∈ votes, i < fresh) (unique : votes.Nodup) :
    let block := closeAxis x axis fresh votes
    (block.gates.flatMap Gate.outputs).Perm
      (List.range' fresh (block.next - fresh) ++ List.range' (coordWidth x * axis) (coordWidth x)) := by
  let sort := sortWires (fresh, votes)
  have sorted : SortBlock.Wiring fresh votes sort := sortWires_wiring fresh votes ready unique
  have feedback : ((feedbackGates x axis sort.next sort.pins).flatMap Gate.outputs).Perm
      (List.range' sort.next (5 * coordWidth x) ++ List.range' (coordWidth x * axis) (coordWidth x)) := by
    simp only [feedbackGates, copyAt, List.flatMap_assoc, copyGates_outputs, List.range_eq_range']
    simpa only [Nat.mul_zero, Nat.add_zero] using feedback_outputs_range sort.next (coordWidth x * axis) 0 (coordWidth x)
  change ((sort.gates ++ feedbackGates x axis sort.next sort.pins).flatMap Gate.outputs).Perm
    (List.range' fresh (sort.next + 5 * coordWidth x - fresh) ++ List.range' (coordWidth x * axis) (coordWidth x))
  rw [List.flatMap_append, sorted.outputs]
  refine (feedback.append_left _).trans ?_
  have start : fresh + (sort.next - fresh) = sort.next := by have := sorted.advances; omega
  have eq : sort.next - fresh + 5 * coordWidth x = sort.next + 5 * coordWidth x - fresh := by
    have := sorted.advances
    omega
  have joined : List.range' fresh (sort.next - fresh) ++ List.range' sort.next (5 * coordWidth x) =
      List.range' fresh (sort.next + 5 * coordWidth x - fresh) := by
    simpa only [start, eq] using (List.range'_append_1 (s := fresh) (m := sort.next - fresh) (n := 5 * coordWidth x))
  rw [← List.append_assoc, joined]

ptime_compile closeAxis

end TFNP.StrongSpernerToPureCircuit
