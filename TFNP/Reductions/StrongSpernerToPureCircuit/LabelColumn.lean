import TFNP.Reductions.StrongSpernerToPureCircuit.BooleanEvaluation
import TFNP.Reductions.StrongSpernerToPureCircuit.BoundaryLabel
import TFNP.Reductions.StrongSpernerToPureCircuit.PurificationCircuit
import TFNP.Reductions.StrongSpernerToPureCircuit.SortCircuit
import TFNP.Reductions.StrongSpernerToPureCircuit.Thermometer

/-!
# Evaluating the StrongSperner labels on a column

Sort each unary block into descending order and add a zero sentinel.
Feed these thermometer blocks to the supplied Boolean circuit, then apply
the same boundary overrides as the StrongSperner verifier.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §3.2, Step 2 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.StrongSpernerToPureCircuit

open PureCircuit LabelBlock
open PurificationTree (columnOnes)

private def axisWires (x : StrongSperner.Instance) (column axis : Nat) : List Nat :=
  (List.range (coordWidth x)).map fun j => rootLeafWire x (coordWidth x * axis + j) column

private def axisSortWidth (x : StrongSperner.Instance) : Nat :=
  compareSize * (coordWidth x * (coordWidth x - 1) / 2)

private def axisSort (x : StrongSperner.Instance) (column fresh axis : Nat) : SortBlock :=
  sortWires (fresh + axisSortWidth x * axis, axisWires x column axis)

private def thermometerPins (sorts : List SortBlock) (sentinel : Nat) : List (List Nat) :=
  sorts.map fun sort => sort.pins.reverse ++ [sentinel]

private def axisBoundary (x : StrongSperner.Instance) (thermometers : List (List Nat))
    (labels : List Nat) (fresh axis : Nat) : LabelBlock :=
  let row := thermometers[axis]?.getD []
  boundaryLabel (pinAt row 0) (pinAt row (coordWidth x - 1)) (pinAt labels axis)
    (fresh + boundaryWidth * axis)

def labelColumnWidth (x : StrongSperner.Instance) : Nat :=
  constantWidth + axisSortWidth x * x.axes.length + booleanWidth x.labeling + boundaryWidth * x.axes.length

/-- Emit the label gates for one column of the purification circuit. -/
def labelColumn (x : StrongSperner.Instance) (column fresh : Nat) : BooleanBlock :=
  let seed := constants (rootLeafWire x 0 column) fresh
  let indices := List.range x.axes.length
  let sorts := indices.map (axisSort x column seed.next)
  let thermometers := thermometerPins sorts (falsePin fresh)
  let label := compileBoolean (x.labeling, thermometers.flatten, seed.next + axisSortWidth x * x.axes.length)
  let boundary := indices.map (axisBoundary x thermometers label.pins label.next)
  ⟨seed.gates ++ (sorts.flatMap SortBlock.gates ++ (label.gates ++ boundary.flatMap LabelBlock.gates)),
    label.next + boundaryWidth * x.axes.length, boundary.map LabelBlock.output⟩

theorem labelColumn_next (x : StrongSperner.Instance) (column fresh : Nat) :
    (labelColumn x column fresh).next = fresh + labelColumnWidth x := by
  simp only [labelColumn, compileBoolean_next, constants_next, labelColumnWidth, Nat.add_assoc]

theorem labelColumn_pinCount (x : StrongSperner.Instance) (column fresh : Nat) :
    (labelColumn x column fresh).pins.length = x.axes.length := by
  simp only [labelColumn, List.length_map, List.length_range]

private theorem rootIndex_bound (x : StrongSperner.Instance) {axis j : Nat} (ha : axis < x.axes.length)
    (hj : j < coordWidth x) : coordWidth x * axis + j < impurityBudget x := by
  have scaled := Nat.mul_le_mul_left (coordWidth x) (Nat.succ_le_of_lt ha)
  rw [Nat.mul_succ, Nat.mul_comm (coordWidth x) x.axes.length] at scaled
  unfold impurityBudget
  omega

private theorem axisWires_ready (x : StrongSperner.Instance) (column axis : Nat)
    (axisBound : axis < x.axes.length) : ∀ i ∈ axisWires x column axis, i < purificationLimit x := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact rootLeafWire_bound x _ column (rootIndex_bound x axisBound (List.mem_range.mp hj))

private theorem axisWires_unique (x : StrongSperner.Instance) (column axis : Nat) : (axisWires x column axis).Nodup := by
  apply List.nodup_range.map
  intro a b same
  have indices := (rootLeafWire_strict x column).injective same
  omega

private theorem axisSort_next (x : StrongSperner.Instance) (column fresh axis : Nat) :
    (axisSort x column fresh axis).next = fresh + axisSortWidth x * (axis + 1) := by
  have width : (axisWires x column axis).length = coordWidth x := by simp [axisWires]
  change fresh + axisSortWidth x * axis + compareSize *
    ((axisWires x column axis).reverse.length * ((axisWires x column axis).reverse.length - 1) / 2) = _
  rw [List.length_reverse, width, ← show axisSortWidth x = compareSize *
    (coordWidth x * (coordWidth x - 1) / 2) from rfl, Nat.mul_succ, Nat.add_assoc]

private theorem axisSort_wiring (x : StrongSperner.Instance) (column fresh axis : Nat)
    (start : purificationLimit x ≤ fresh) (inRange : axis < x.axes.length) :
    SortBlock.Wiring (fresh + axisSortWidth x * axis) (axisWires x column axis) (axisSort x column fresh axis) :=
  sortWires_wiring _ _ (fun i hi => ((axisWires_ready x column axis inRange i hi).trans_le start).trans_le
    (Nat.le_add_right _ _)) (axisWires_unique x column axis)

private theorem axisSort_pinCount (x : StrongSperner.Instance) (column fresh axis : Nat) :
    (axisSort x column fresh axis).pins.length = coordWidth x := by
  change ((List.range (axisWires x column axis).reverse.length).map _).length = coordWidth x
  simp [axisWires]

private theorem allSorts_wiring (x : StrongSperner.Instance) (column fresh : Nat) (ready : purificationLimit x ≤ fresh) :
    GateWiring fresh (fresh + axisSortWidth x * x.axes.length)
      ((List.range x.axes.length).flatMap fun i => (axisSort x column fresh i).gates) := by
  have all (i : Nat) (hi : i ∈ List.range' 0 x.axes.length) :
      GateWiring (fresh + axisSortWidth x * i) (fresh + axisSortWidth x * (i + 1))
        (axisSort x column fresh i).gates := by
    have h := axisSort_wiring x column fresh i ready (by simpa [List.range_eq_range'] using hi)
    rw [← axisSort_next x column fresh i]
    exact ⟨h.outputs, h.basis, h.valid⟩
  simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.range_eq_range'] using
    GateWiring.indexed fresh (axisSortWidth x) 0 x.axes.length (fun i => (axisSort x column fresh i).gates) all

private theorem seed_below_purification (x : StrongSperner.Instance) (valid : x.valid = true) (column : Nat) :
    rootLeafWire x 0 column < purificationLimit x := by
  apply rootLeafWire_bound
  simp only [StrongSperner.Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  have coord : 0 < coordWidth x := by unfold coordWidth; omega
  exact Nat.mul_pos valid.1.1.1.2 coord

private theorem thermometerPin_ready (x : StrongSperner.Instance) (column fresh : Nat)
    (space : purificationLimit x ≤ fresh) :
    let start := fresh + constantWidth
    let sorts := (List.range x.axes.length).map (axisSort x column start)
    ∀ wire ∈ (thermometerPins sorts (falsePin fresh)).flatten,
      wire < start + axisSortWidth x * x.axes.length := by
  intro start sorts wire member
  obtain ⟨row, inRows, inRow⟩ := List.mem_flatten.mp member
  obtain ⟨sort, inSorts, rfl⟩ := List.mem_map.mp inRows
  obtain ⟨axis, rawIndex, rfl⟩ := List.mem_map.mp inSorts
  have index := List.mem_range.mp rawIndex
  rcases List.mem_append.mp inRow with inside | sentinel
  · have h := axisSort_wiring x column start axis (space.trans (Nat.le_add_right ..)) index
    have below := h.pinReady wire (List.mem_reverse.mp inside)
    rw [axisSort_next] at below
    exact below.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt index)) _)
  · obtain rfl := List.mem_singleton.mp sentinel
    have bound : falsePin fresh < start := by unfold falsePin start constantWidth; omega
    exact bound.trans_le (Nat.le_add_right ..)

private theorem thermometerPin_width (x : StrongSperner.Instance) (column fresh : Nat)
    (valid : x.valid = true) :
    ((thermometerPins ((List.range x.axes.length).map (axisSort x column (fresh + constantWidth)))
      (falsePin fresh)).flatten).length = x.labeling.inputWidth := by
  have source := valid
  simp only [StrongSperner.Instance.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at source
  have oneMore : coordWidth x + 1 = x.side.length := by unfold coordWidth; omega
  let row := fun i => (axisSort x column (fresh + constantWidth) i).pins.reverse ++ [falsePin fresh]
  have len (i : Nat) : (row i).length = x.side.length := by
    change ((axisSort x column (fresh + constantWidth) i).pins.reverse ++ [falsePin fresh]).length = _
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]
    rw [axisSort_pinCount, oneMore]
  change (((List.range x.axes.length).map (axisSort x column (fresh + constantWidth))).map
    (fun sort => sort.pins.reverse ++ [falsePin fresh])).flatten.length = _
  rw [List.map_map]
  change ((List.range x.axes.length).map row).flatten.length = _
  have count (indices : List Nat) : (indices.map row).flatten.length = indices.length * x.side.length := by
    induction indices with
    | nil => simp
    | cons i indices ih => simp only [List.map_cons, List.flatten_cons, List.length_append, len, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [count, List.length_range]
  exact source.1.2.symm

private theorem thermometer_at (x : StrongSperner.Instance) (column bank sentinelWire axis : Nat)
    (ha : axis < x.axes.length) :
    (thermometerPins ((List.range x.axes.length).map (axisSort x column bank)) sentinelWire)[axis]?.getD [] =
      (axisSort x column bank axis).pins.reverse ++ [sentinelWire] := by
  simp only [thermometerPins, List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some]

private theorem pin_mem {pins : List Nat} {i : Nat} (hi : i < pins.length) : pinAt pins i ∈ pins := by
  simp only [pinAt, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem labelColumn_wiring (x : StrongSperner.Instance) (column fresh : Nat)
    (valid : x.valid = true) (reserved : purificationLimit x ≤ fresh) :
    GateWiring fresh (labelColumn x column fresh).next (labelColumn x column fresh).gates := by
  let seed := constants (rootLeafWire x 0 column) fresh
  let indices := List.range x.axes.length
  let sorts := indices.map (axisSort x column seed.next)
  let thermometers := thermometerPins sorts (falsePin fresh)
  let labelStart := seed.next + axisSortWidth x * x.axes.length
  let label := compileBoolean (x.labeling, thermometers.flatten, labelStart)
  let boundary := indices.map (axisBoundary x thermometers label.pins label.next)
  have source := valid
  simp only [StrongSperner.Instance.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at source
  have seedReady := (seed_below_purification x valid column).trans_le reserved
  have seeded : Wiring fresh seed := constants_wiring seedReady
  have seededWiring : GateWiring fresh seed.next seed.gates := ⟨seeded.outputs, seeded.basis, seeded.valid⟩
  have sortWiring : GateWiring seed.next labelStart (sorts.flatMap SortBlock.gates) := by
    simpa only [sorts, indices, List.flatMap_map, Function.comp_def, labelStart] using
      allSorts_wiring x column seed.next (reserved.trans seeded.advances)
  have portsWidth : thermometers.flatten.length = x.labeling.inputWidth := thermometerPin_width x column fresh valid
  have hasPorts : 0 < thermometers.flatten.length := by
    rw [portsWidth, source.1.2]
    exact Nat.mul_pos source.1.1.1.2 (by omega)
  have purePins : ∀ w ∈ thermometers.flatten, w < labelStart := thermometerPin_ready x column fresh reserved
  have labelWiring : GateWiring labelStart label.next label.gates :=
    compileBoolean_wiring x.labeling thermometers.flatten labelStart source.1.1.2 portsWidth hasPorts
      (fun i hi => purePins _ (pin_mem hi))
  have labelPins := compileBoolean_pins_bound x.labeling thermometers.flatten labelStart source.1.1.2
  have labelWidens : labelStart ≤ label.next := by rw [show label.next = labelStart + booleanWidth x.labeling from compileBoolean_next ..]; omega
  have labelsWidth : label.pins.length = x.axes.length := (compileBoolean_pinCount ..).trans source.2
  have thermalWidth : thermometers.length = x.axes.length := by simp [thermometers, thermometerPins, sorts, indices]
  have boundaryWiring (axis : Nat) (ha : axis ∈ List.range' 0 x.axes.length) :
      GateWiring (label.next + boundaryWidth * axis) (label.next + boundaryWidth * (axis + 1))
        (axisBoundary x thermometers label.pins label.next axis).gates := by
    let start := label.next + boundaryWidth * axis
    let row := thermometers[axis]?.getD []
    have axisBound : axis < x.axes.length := by simpa only [Nat.zero_add] using (List.mem_range'_1.mp ha).2
    have axisMem : row ∈ thermometers := by
      have actual : axis < thermometers.length := thermalWidth.symm ▸ axisBound
      change thermometers[axis]?.getD [] ∈ thermometers
      rw [List.getElem?_eq_getElem actual, Option.getD_some]
      exact List.getElem_mem actual
    have rowLen : row.length = coordWidth x + 1 := by
      unfold row thermometers sorts indices
      rw [thermometer_at x column seed.next (falsePin fresh) axis axisBound]
      simp only [List.length_append, List.length_reverse, axisSort_pinCount, List.length_cons, List.length_nil]
    have below (i : Nat) (hi : i < row.length) : pinAt row i < start := by
      exact ((purePins _ (List.mem_flatten.mpr ⟨row, axisMem, pin_mem hi⟩)).trans_le labelWidens).trans_le
        (Nat.le_add_right ..)
    have raw : pinAt label.pins axis < start :=
      (labelPins _ (pin_mem (labelsWidth.symm ▸ axisBound))).trans_le (Nat.le_add_right ..)
    have w := boundaryLabel_wiring (below 0 (by omega)) (below (coordWidth x - 1) (by omega)) raw
    have eq : (axisBoundary x thermometers label.pins label.next axis).next = label.next + boundaryWidth * (axis + 1) := by
      simp only [axisBoundary, boundaryLabel_next, Nat.mul_succ, Nat.add_assoc]
    rw [← eq]
    exact ⟨w.outputs, w.basis, w.valid⟩
  have boundaries : GateWiring label.next (label.next + boundaryWidth * x.axes.length)
      (boundary.flatMap LabelBlock.gates) := by
    simpa only [boundary, indices, List.flatMap_map, Function.comp_def, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
      List.range_eq_range'] using GateWiring.indexed label.next boundaryWidth 0 x.axes.length
      (fun i => (axisBoundary x thermometers label.pins label.next i).gates) boundaryWiring
  exact seededWiring.append (sortWiring.append (labelWiring.append boundaries
    ⟨labelWidens, Nat.le_add_right ..⟩) ⟨Nat.le_add_right .., labelWidens.trans (Nat.le_add_right ..)⟩)
    ⟨seeded.advances, (Nat.le_add_right seed.next (axisSortWidth x * x.axes.length)).trans
      (labelWidens.trans (Nat.le_add_right ..))⟩

/-- Address an output of a label block without constructing its gates. -/
def labelPin (x : StrongSperner.Instance) (fresh axis : Nat) : Nat :=
  fresh + (labelColumnWidth x - boundaryWidth * x.axes.length) + boundaryWidth * axis + (boundaryWidth - 1)

theorem labelColumn_pin (x : StrongSperner.Instance) (column fresh axis : Nat) (ha : axis < x.axes.length) :
    pinAt (labelColumn x column fresh).pins axis = labelPin x fresh axis := by
  simp only [labelColumn, pinAt, List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some,
    axisBoundary, boundaryLabel_output, compileBoolean_next, constants_next, labelPin, labelColumnWidth]
  rw [Nat.add_sub_cancel]
  omega

theorem labelColumn_pin_bounds (x : StrongSperner.Instance) (column fresh axis : Nat) (ha : axis < x.axes.length) :
    fresh ≤ pinAt (labelColumn x column fresh).pins axis ∧
      pinAt (labelColumn x column fresh).pins axis < (labelColumn x column fresh).next := by
  rw [labelColumn_pin x column fresh axis ha, labelColumn_next]
  have scale := Nat.mul_le_mul_left boundaryWidth (Nat.succ_le_of_lt ha)
  simp only [Nat.mul_succ, boundaryWidth, labelPin, labelColumnWidth, Nat.add_sub_cancel] at scale ⊢
  omega

/-- The StrongSperner point represented by the purification leaves in a column. -/
def wireColumnPoint (x : StrongSperner.Instance) (values : List Value) (column : Nat) : StrongSperner.Point :=
  StrongSperner.columnPoint ((List.range x.axes.length).map (axisRoots x values)) column

def PureColumn (x : StrongSperner.Instance) (values : List Value) (column : Nat) : Prop :=
  ∀ axis < x.axes.length, ∀ tree ∈ axisRoots x values axis, Gate.read tree.leaves column ≠ .indeterminate

private theorem axisInputs_read (x : StrongSperner.Instance) (values : List Value) (column axis : Nat)
    (valid : x.valid = true) (hc : column < copyCount x) :
    (axisWires x column axis).map (Gate.read values) =
      (axisRoots x values axis).map (fun t => Gate.read t.leaves column) := by
  simp only [axisWires, axisRoots, List.map_map, Function.comp_def, traceRoot_leaf_reads]
  apply List.map_congr_left
  intro j _
  let root := coordWidth x * axis + j
  have hi : column < (rootLeafWires x root).length := (rootLeafWires_width x root valid).symm ▸ hc
  change Gate.read values (rootLeafWire x root column) =
    Gate.read ((rootLeafWires x root).map (Gate.read values)) column
  rw [← rootLeafWire_lookup x root column valid hc]
  simp only [Gate.read, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private theorem wireColumnPoint_coord (x : StrongSperner.Instance) (values : List Value) (column axis : Nat)
    (ha : axis < x.axes.length) :
    (wireColumnPoint x values column)[axis]?.getD [] =
      List.replicate (columnOnes (axisRoots x values axis) column) () := by
  simp only [wireColumnPoint, StrongSperner.columnPoint, List.getElem?_map, List.getElem?_range ha,
    Option.map_some, Option.getD_some]

private theorem thermometer_row_correct (x : StrongSperner.Instance) (values : List Value)
    (column bank sentinelWire axis : Nat) (valid : x.valid = true) (hc : column < copyCount x)
    (ha : axis < x.axes.length) (pure : PureColumn x values column)
    (sentinel : Gate.read values sentinelWire = .zero)
    (accepted : ∀ g ∈ (axisSort x column bank axis).gates, g.accepts values = true) :
    ((axisSort x column bank axis).pins.reverse ++ [sentinelWire]).map (Gate.read values) =
      (x.thermometer ((wireColumnPoint x values column)[axis]?.getD [])).map signValue := by
  let input := (axisWires x column axis).map (Gate.read values)
  let output := (axisSort x column bank axis).pins.map (Gate.read values)
  have inputPure : ∀ v ∈ input, v ≠ .indeterminate := by
    intro v hv
    change v ∈ (axisWires x column axis).map (Gate.read values) at hv
    rw [axisInputs_read x values column axis valid hc] at hv
    obtain ⟨tree, ht, rfl⟩ := List.mem_map.mp hv
    exact pure axis ha tree ht
  have checked : SortCheck input output := sortWires_checked values _ _ accepted
  have dims := valid
  simp only [StrongSperner.Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at dims
  have inputLen : input.length + 1 = x.side.length := by
    simp only [input, axisWires, List.length_map, List.length_range, coordWidth]
    omega
  have count : input.count .one = columnOnes (axisRoots x values axis) column := by
    unfold input
    rw [axisInputs_read x values column axis valid hc, List.count_eq_countP, List.countP_map]
    rfl
  have outputPure : ∀ v ∈ output.reverse, v ≠ .indeterminate :=
    fun v hv => checked.pure_outputs inputPure v (List.mem_reverse.mp hv)
  have readBits : (output.reverse.map (fun v => signValue (v == .one))) = output.reverse := by
    calc
      _ = output.reverse.map id := by
        apply List.map_congr_left
        intro v hv
        cases v with
        | zero => rfl
        | one => rfl
        | indeterminate => exact (outputPure _ hv rfl).elim
      _ = _ := List.map_id _
  have shape := congrArg (List.map signValue) (checked.thermometer inputPure)
  simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil] at shape
  rw [readBits, inputLen, count] at shape
  rw [List.map_append, List.map_reverse, List.map_cons, List.map_nil, sentinel,
    wireColumnPoint_coord x values column axis ha]
  simpa only [output, show signValue false = .zero from rfl, StrongSperner.Instance.thermometer,
    List.length_replicate, List.map_map, Function.comp_def] using shape

private theorem readPin_of_map {pins : List Nat} {values : List Value} {bits : Bits}
    (equal : pins.map (Gate.read values) = bits.map signValue) {i : Nat} (hi : i < pins.length) :
    Gate.read values (pinAt pins i) = signValue (bits[i]?.getD false) := by
  have len := congrArg List.length equal
  simp only [List.length_map] at len
  have hj : i < bits.length := len ▸ hi
  have read := congrArg (fun (xs : List Value) => xs[i]?) equal
  simpa only [pinAt, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some, Option.some.injEq] using read

private theorem read_thermometers (x : StrongSperner.Instance) (values : List Value) (column bank sentinelWire : Nat)
    (valid : x.valid = true) (hc : column < copyCount x) (pure : PureColumn x values column)
    (sentinel : Gate.read values sentinelWire = .zero)
    (accepted : ∀ axis < x.axes.length, ∀ g ∈ (axisSort x column bank axis).gates, g.accepts values = true) :
    (thermometerPins ((List.range x.axes.length).map (axisSort x column bank)) sentinelWire).flatten.map
      (Gate.read values) = ((wireColumnPoint x values column).flatMap x.thermometer).map signValue := by
  simp only [thermometerPins, wireColumnPoint, StrongSperner.columnPoint, List.map_map, Function.comp_def,
    ← List.flatMap_def, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro axis mem
  have ha := List.mem_range.mp mem
  have row := thermometer_row_correct x values column bank sentinelWire axis valid hc ha pure sentinel (accepted axis ha)
  rw [wireColumnPoint_coord x values column axis ha] at row
  exact row

private theorem boundary_bits (x : StrongSperner.Instance) (p : StrongSperner.Point) (axis : Nat) (raw : Bool)
    (ha : axis < x.axes.length) (side : 2 ≤ x.side.length)
    (dim : (p[axis]?.getD []).length ≤ coordWidth x)
    (correct : raw = (x.labeling.eval (p.flatMap x.thermometer))[axis]?.getD false) :
    (if !decide (0 < (p[axis]?.getD []).length) then true
      else if decide (coordWidth x - 1 < (p[axis]?.getD []).length) then false else raw) =
      (x.signs p)[axis]?.getD false := by
  simp only [StrongSperner.Instance.signs, List.getElem?_map, List.getElem?_range ha,
    Option.map_some, Option.getD_some, beq_iff_eq]
  generalize hn : (p[axis]?.getD []).length = n at dim ⊢
  by_cases lo : n = 0
  · simp [lo]
  · have positive : 0 < n := by omega
    rw [decide_eq_true positive]
    by_cases hi : n + 1 = x.side.length
    · have last : coordWidth x - 1 < n := by unfold coordWidth; omega
      simp [lo, hi, decide_eq_true last]
    · have last : ¬ coordWidth x - 1 < n := by unfold coordWidth at dim ⊢; omega
      simp [lo, hi, decide_eq_false last, correct]

/-- On a pure column, each emitted label is the matching sign of the decoded point. -/
theorem labelColumn_correct (x : StrongSperner.Instance) (values : List Value) (column fresh axis : Nat)
    (valid : x.valid = true) (hc : column < copyCount x) (ha : axis < x.axes.length)
    (pure : PureColumn x values column)
    (accepted : ∀ g ∈ (labelColumn x column fresh).gates, g.accepts values = true) :
    Gate.read values (pinAt (labelColumn x column fresh).pins axis) =
      signValue ((x.signs (wireColumnPoint x values column))[axis]?.getD false) := by
  let seed := constants (rootLeafWire x 0 column) fresh
  let indices := List.range x.axes.length
  let sorts := indices.map (axisSort x column seed.next)
  let thermometers := thermometerPins sorts (falsePin fresh)
  let labelStart := seed.next + axisSortWidth x * x.axes.length
  let label := compileBoolean (x.labeling, thermometers.flatten, labelStart)
  let boundary := indices.map (axisBoundary x thermometers label.pins label.next)
  let point := wireColumnPoint x values column
  let coord := point[axis]?.getD []
  have source := valid
  simp only [StrongSperner.Instance.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at source
  change ∀ g ∈ seed.gates ++ (sorts.flatMap SortBlock.gates ++ (label.gates ++ boundary.flatMap LabelBlock.gates)),
    g.accepts values = true at accepted
  have acceptSort (i : Nat) (hi : i < x.axes.length) (g : Gate) (hg : g ∈ (axisSort x column seed.next i).gates) :
      g.accepts values = true := by
    exact accepted g (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hg⟩)))
  have seedPure : Gate.read values (rootLeafWire x 0 column) ≠ .indeterminate := by
    have r : rootLeafWire x 0 column ∈ axisWires x column 0 := by
      have width : 0 < coordWidth x := by unfold coordWidth; omega
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr width, by simp⟩
    have h : Gate.read values (rootLeafWire x 0 column) ∈ (axisWires x column 0).map (Gate.read values) :=
      List.mem_map_of_mem r
    rw [axisInputs_read x values column 0 valid hc] at h
    obtain ⟨t, ht, value⟩ := List.mem_map.mp h
    rw [← value]
    exact pure 0 source.1.1.1.2 t ht
  have seedBit : Gate.read values (rootLeafWire x 0 column) =
      signValue (Gate.read values (rootLeafWire x 0 column) == .one) := by
    cases hv : Gate.read values (rootLeafWire x 0 column) with
    | zero => rfl
    | one => rfl
    | indeterminate => exact (seedPure hv).elim
  have zero := (constants_correct values (rootLeafWire x 0 column) fresh _ seedBit
    (fun g hg => accepted g (List.mem_append_left _ hg))).1
  have allReads : thermometers.flatten.map (Gate.read values) = (point.flatMap x.thermometer).map signValue :=
    read_thermometers x values column seed.next (falsePin fresh) valid hc pure zero acceptSort
  have width : thermometers.flatten.length = x.labeling.inputWidth := thermometerPin_width x column fresh valid
  have nonempty : 0 < thermometers.flatten.length := by
    rw [width, source.1.2]
    exact Nat.mul_pos source.1.1.1.2 (by omega)
  have rawLabels : label.pins.map (Gate.read values) = (x.labeling.eval (point.flatMap x.thermometer)).map signValue :=
    compileBoolean_correct x.labeling thermometers.flatten labelStart values (point.flatMap x.thermometer)
      source.1.1.2 width nonempty (fun _ hi => readPin_of_map allReads hi)
      (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hg))))
  let row := thermometers[axis]?.getD []
  have rowRead : row.map (Gate.read values) = (x.thermometer coord).map signValue := by
    rw [show row = (axisSort x column seed.next axis).pins.reverse ++ [falsePin fresh] from
      thermometer_at x column seed.next (falsePin fresh) axis ha]
    exact thermometer_row_correct x values column seed.next (falsePin fresh) axis valid hc ha pure zero
      (acceptSort axis ha)
  have rowLength : row.length = x.side.length := by
    simpa only [List.length_map, StrongSperner.Instance.thermometer, List.length_range] using
      congrArg List.length rowRead
  have bitAt (i : Nat) (hi : i < x.side.length) :
      Gate.read values (pinAt row i) = signValue (decide (i < coord.length)) := by
    have b := readPin_of_map rowRead (rowLength.symm ▸ hi)
    simpa only [StrongSperner.Instance.thermometer, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some] using b
  have rawWidth : label.pins.length = x.axes.length := (compileBoolean_pinCount ..).trans source.2
  let raw := (x.labeling.eval (point.flatMap x.thermometer))[axis]?.getD false
  have rawRead : Gate.read values (pinAt label.pins axis) = signValue raw :=
    readPin_of_map rawLabels (rawWidth.symm ▸ ha)
  let stage := axisBoundary x thermometers label.pins label.next axis
  have stageRead := boundaryLabel_correct values (pinAt row 0) (pinAt row (coordWidth x - 1))
    (pinAt label.pins axis) (label.next + boundaryWidth * axis) (decide (0 < coord.length))
    (decide (coordWidth x - 1 < coord.length)) raw (bitAt 0 (by omega))
    (bitAt _ (by unfold coordWidth; omega)) rawRead (fun g hg => accepted g
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨stage, List.mem_map.mpr ⟨axis, List.mem_range.mpr ha, rfl⟩, hg⟩)))))
  have dimension : coord.length ≤ coordWidth x := by
    rw [show coord = List.replicate (columnOnes (axisRoots x values axis) column) () from
      wireColumnPoint_coord x values column axis ha, List.length_replicate, ← axisRoots_length x values axis]
    exact List.countP_le_length
  have bounds := boundary_bits x point axis raw ha source.1.1.1.1 dimension rfl
  have atPin : pinAt (labelColumn x column fresh).pins axis = stage.output := by
    simp only [labelColumn, pinAt, List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some]
    rfl
  rw [atPin, ← bounds]
  exact stageRead

ptime_compile labelColumn

end TFNP.StrongSpernerToPureCircuit
