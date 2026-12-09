import TFNP.Reductions.StrongSpernerToPureCircuit.LabelColumn
import TFNP.Reductions.StrongSpernerToPureCircuit.CloseAxis
import TFNP.Reductions.StrongSpernerToPureCircuit.Recovery

/-!
# StrongSperner to PureCircuit

Purify the unary coordinates into columns, compute their labels, then sort
and feed the labels back to their coordinate wires. Recover a sign-covering
witness by reading the pure columns and trimming the resulting point list.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §3.2 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.StrongSpernerToPureCircuit

open PureCircuit LabelBlock PTime.Encoding

private def columnStart (x : StrongSperner.Instance) (column : Nat) : Nat :=
  purificationLimit x + labelColumnWidth x * column

private def labelBank (x : StrongSperner.Instance) : List Gate :=
  let start := purificationLimit x
  let stride := labelColumnWidth x
  (List.range (copyCount x)).flatMap fun column => (labelColumn x column (start + stride * column)).gates

private def votes (x : StrongSperner.Instance) (axis : Nat) : List Nat :=
  let first := labelPin x (purificationLimit x) axis
  let stride := labelColumnWidth x
  (List.range (copyCount x)).map fun column => first + stride * column

private def closeWidth (x : StrongSperner.Instance) : Nat :=
  compareSize * (copyCount x * (copyCount x - 1) / 2) + 5 * coordWidth x

private def closeStart (x : StrongSperner.Instance) (axis : Nat) : Nat :=
  columnStart x (copyCount x) + closeWidth x * axis

private def closedAxis (x : StrongSperner.Instance) (axis : Nat) : SortBlock :=
  closeAxis x axis (closeStart x axis) (votes x axis)

private def feedbackBank (x : StrongSperner.Instance) : List Gate :=
  let start := columnStart x (copyCount x)
  let stride := closeWidth x
  (List.range x.axes.length).flatMap fun axis => (closeAxis x axis (start + stride * axis) (votes x axis)).gates

/-- The same layout is used for all instances. Recovery handles invalid inputs. -/
def build (x : StrongSperner.Instance) : PureCircuit.Instance :=
  ⟨List.replicate (closeStart x x.axes.length) (), purificationGates x ++ (labelBank x ++ feedbackBank x)⟩

def recover : StrongSperner.Instance × PureCircuit.Answer → StrongSperner.Answer
  | (x, .assignment values) =>
    if x.valid then .points (StrongSperner.trimPoints (x, recoverCandidates (x, values)))
    else .invalidInstance
  | (_, .invalidInstance) => .invalidInstance

private theorem labelBank_wiring (x : StrongSperner.Instance) (valid : x.valid = true) :
    GateWiring (purificationLimit x) (columnStart x (copyCount x)) (labelBank x) := by
  have stage (column : Nat) (_ : column ∈ List.range' 0 (copyCount x)) :
      GateWiring (columnStart x column) (columnStart x (column + 1))
        (labelColumn x column (columnStart x column)).gates := by
    have layout := labelColumn_wiring x column (columnStart x column) valid (Nat.le_add_right ..)
    have next : (labelColumn x column (columnStart x column)).next = columnStart x (column + 1) := by
      simp only [labelColumn_next, columnStart, Nat.mul_succ, Nat.add_assoc]
    rw [next] at layout
    exact layout
  simpa only [labelBank, columnStart, Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.range_eq_range'] using
    GateWiring.indexed (purificationLimit x) (labelColumnWidth x) 0 (copyCount x)
      (fun column => (labelColumn x column (columnStart x column)).gates) stage

private theorem vote_pin (x : StrongSperner.Instance) (axis column : Nat) (ha : axis < x.axes.length)
    (hc : column < copyCount x) :
    pinAt (votes x axis) column = pinAt (labelColumn x column (columnStart x column)).pins axis := by
  rw [labelColumn_pin x column (columnStart x column) axis ha]
  simp only [votes, pinAt, List.getElem?_map, List.getElem?_range hc, Option.map_some, Option.getD_some,
    labelPin, columnStart]
  omega

private theorem voteWidth (x : StrongSperner.Instance) (axis : Nat) : (votes x axis).length = copyCount x := by
  simp only [votes, List.length_map, List.length_range]

private theorem votes_ready (x : StrongSperner.Instance) (axis : Nat) (ha : axis < x.axes.length) :
    ∀ i ∈ votes x axis, i < closeStart x axis := by
  intro i hi
  obtain ⟨column, hc, eq⟩ := List.mem_iff_getElem.mp hi
  have columnBound : column < copyCount x := voteWidth x axis ▸ hc
  have h := (labelColumn_pin_bounds x column (columnStart x column) axis ha).2
  rw [← vote_pin x axis column ha columnBound, labelColumn_next] at h
  simp only [pinAt, List.getElem?_eq_getElem hc, Option.getD_some, eq] at h
  have next : columnStart x column + labelColumnWidth x = columnStart x (column + 1) := by
    simp only [columnStart, Nat.mul_succ, Nat.add_assoc]
  rw [next] at h
  apply h.trans_le
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt columnBound)) _).trans
    (Nat.le_add_right ..)

private theorem votes_unique (x : StrongSperner.Instance) (axis : Nat) : (votes x axis).Nodup := by
  have positive : 0 < labelColumnWidth x := by unfold labelColumnWidth constantWidth; omega
  apply List.nodup_range.map
  intro i j eq
  change labelPin x (purificationLimit x) axis + labelColumnWidth x * i =
    labelPin x (purificationLimit x) axis + labelColumnWidth x * j at eq
  apply Nat.eq_of_mul_eq_mul_left positive
  omega

private theorem closed_next (x : StrongSperner.Instance) (axis : Nat) :
    (closedAxis x axis).next = closeStart x (axis + 1) := by
  change closeStart x axis + compareSize * ((votes x axis).reverse.length *
    ((votes x axis).reverse.length - 1) / 2) + 5 * coordWidth x = _
  simp only [List.length_reverse, voteWidth, closeStart, Nat.mul_succ, closeWidth, Nat.add_assoc]

private theorem closed_outputs (x : StrongSperner.Instance) (axis : Nat) (ha : axis < x.axes.length) :
    ((closedAxis x axis).gates.flatMap Gate.outputs).Perm
      (List.range' (closeStart x axis) (closeWidth x) ++ List.range' (coordWidth x * axis) (coordWidth x)) := by
  have outputs := closeAxis_outputs x axis (closeStart x axis) (votes x axis) (votes_ready x axis ha)
    (votes_unique x axis)
  change ((closedAxis x axis).gates.flatMap Gate.outputs).Perm
    (List.range' (closeStart x axis) ((closedAxis x axis).next - closeStart x axis) ++ _) at outputs
  rw [closed_next, show closeStart x (axis + 1) = closeStart x axis + closeWidth x by
    simp only [closeStart, Nat.mul_succ, Nat.add_assoc], Nat.add_sub_cancel_left] at outputs
  exact outputs

private theorem range_outputs (x : StrongSperner.Instance) (first count : Nat) (within : first + count ≤ x.axes.length) :
    (((List.range' first count).flatMap fun axis => (closedAxis x axis).gates).flatMap Gate.outputs).Perm
      (List.range' (closeStart x first) (count * closeWidth x) ++
        List.range' (coordWidth x * first) (count * coordWidth x)) := by
  induction count generalizing first with
  | zero => simp
  | succ count ih =>
    have head := closed_outputs x first (by omega)
    have tail := ih (first + 1) (by omega)
    rw [List.range'_succ, List.flatMap_cons, List.flatMap_append]
    refine (head.append tail).trans ?_
    rw [show closeStart x (first + 1) = closeStart x first + closeWidth x by
      simp only [closeStart, Nat.mul_succ, Nat.add_assoc], Nat.mul_succ]
    rw [Nat.succ_mul, Nat.succ_mul]
    rw [Nat.add_comm (count * closeWidth x), Nat.add_comm (count * coordWidth x)]
    rw [← List.range'_append_1 (m := closeWidth x), ← List.range'_append_1 (m := coordWidth x)]
    have swap : (List.range' (coordWidth x * first) (coordWidth x) ++
        List.range' (closeStart x first + closeWidth x) (count * closeWidth x)).Perm
        (List.range' (closeStart x first + closeWidth x) (count * closeWidth x) ++
          List.range' (coordWidth x * first) (coordWidth x)) := List.perm_append_comm
    simpa only [List.append_assoc] using
      (swap.append_right (List.range' (coordWidth x * first + coordWidth x) (count * coordWidth x))).append_left
        (List.range' (closeStart x first) (closeWidth x))

private theorem feedback_outputs (x : StrongSperner.Instance) :
    ((feedbackBank x).flatMap Gate.outputs).Perm
      (List.range' (columnStart x (copyCount x)) (x.axes.length * closeWidth x) ++
        List.range (impurityBudget x)) := by
  simpa only [feedbackBank, closedAxis, List.range_eq_range', closeStart, impurityBudget, Nat.mul_zero, Nat.add_zero] using
    range_outputs x 0 x.axes.length (by simp)

private theorem build_outputs (x : StrongSperner.Instance) (valid : x.valid = true) :
    (build x).outputWires.Perm (List.range (closeStart x x.axes.length)) := by
  have label := labelBank_wiring x valid
  have feedback := feedback_outputs x
  let roots := impurityBudget x
  let purified := purificationLimit x
  let labeled := columnStart x (copyCount x)
  let closed := closeStart x x.axes.length
  change ((purificationGates x ++ (labelBank x ++ feedbackBank x)).flatMap Gate.outputs).Perm (List.range closed)
  rw [List.flatMap_append, List.flatMap_append, purificationGates_outputs, label.outputs]
  refine (feedback.append_left _ |>.append_left _).trans ?_
  have purifyEnd : roots + roots * (2 * forksPerRoot x) = purified := rfl
  have labelEnd : purified + (labeled - purified) = labeled := by
    have : purified ≤ labeled := Nat.le_add_right ..
    omega
  have lastEnd : labeled + x.axes.length * closeWidth x = closed := by simp only [closed, closeStart, labeled, Nat.mul_comm]
  change (List.range' roots (roots * (2 * forksPerRoot x)) ++
    (List.range' purified (labeled - purified) ++ (List.range' labeled (x.axes.length * closeWidth x) ++ List.range roots))).Perm _
  have join₁ : List.range' roots (roots * (2 * forksPerRoot x)) ++ List.range' purified (labeled - purified) =
      List.range' roots (labeled - roots) := by
    have size : roots * (2 * forksPerRoot x) + (labeled - purified) = labeled - roots := by omega
    simpa only [purifyEnd, size] using (List.range'_append_1 (s := roots)
      (m := roots * (2 * forksPerRoot x)) (n := labeled - purified))
  have join₂ : List.range' roots (labeled - roots) ++ List.range' labeled (x.axes.length * closeWidth x) =
      List.range' roots (closed - roots) := by
    have addr : roots + (labeled - roots) = labeled := by omega
    have size : labeled - roots + x.axes.length * closeWidth x = closed - roots := by omega
    simpa only [addr, size] using (List.range'_append_1 (s := roots)
      (m := labeled - roots) (n := x.axes.length * closeWidth x))
  rw [← List.append_assoc (List.range' purified _), ← List.append_assoc (List.range' roots _),
    ← List.append_assoc (List.range' roots _), join₁, join₂]
  refine List.perm_append_comm.trans ?_
  have size : roots + (closed - roots) = closed := by omega
  apply List.Perm.of_eq
  simpa only [Nat.zero_add, size, ← List.range_eq_range'] using
    (List.range'_append_1 (s := 0) (m := roots) (n := closed - roots))

private theorem gateFacts (x : StrongSperner.Instance) (valid : x.valid = true) :
    ∀ g ∈ (build x).gates, g.wellFormed (closeStart x x.axes.length) = true ∧ g.baseGate = true := by
  have label := labelBank_wiring x valid
  have limits : purificationLimit x ≤ columnStart x (copyCount x) ∧
      columnStart x (copyCount x) ≤ closeStart x x.axes.length := ⟨Nat.le_add_right .., Nat.le_add_right ..⟩
  have extend {g : Gate} {a : Nat} (h : g.wellFormed a = true) (less : a ≤ closeStart x x.axes.length) :
      g.wellFormed (closeStart x x.axes.length) = true := by
    simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨fun i hi => (h.1 i hi).trans_le less, h.2⟩
  intro g membership
  change g ∈ purificationGates x ++ (labelBank x ++ feedbackBank x) at membership
  rcases List.mem_append.mp membership with early | late
  · exact ⟨extend (purificationGates_wellFormed x g early) (limits.1.trans limits.2),
      purificationGates_base x g early⟩
  rcases List.mem_append.mp late with mid | close
  · exact ⟨extend (label.valid g mid) limits.2, label.basis g mid⟩
  obtain ⟨axis, ha, occurs⟩ := List.mem_flatMap.mp close
  have idx := List.mem_range.mp ha
  have space : impurityBudget x ≤ closeStart x axis :=
    (Nat.le_add_right .. : impurityBudget x ≤ purificationLimit x).trans (limits.1.trans (Nat.le_add_right ..))
  have layout := closeAxis_wellFormed x axis (closeStart x axis) (votes x axis) idx space
    (votes_ready x axis idx) (votes_unique x axis) (voteWidth x axis) g occurs
  change g.wellFormed (closedAxis x axis).next = true at layout
  rw [closed_next] at layout
  have cap : closeStart x (axis + 1) ≤ closeStart x x.axes.length :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt idx)) _
  exact ⟨extend layout cap, closeAxis_base x axis (closeStart x axis) (votes x axis)
    (votes_ready x axis idx) (votes_unique x axis) g occurs⟩

theorem build_valid (x : StrongSperner.Instance) (valid : x.valid = true) : (build x).validBase = true := by
  have outputs := build_outputs x valid
  have uniq := outputs.nodup_iff.mpr List.nodup_range
  have len := outputs.length_eq
  simp only [List.length_range] at len
  simp only [Instance.validBase, Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    show (build x).nodes.length = closeStart x x.axes.length by simp only [build, List.length_replicate]]
  exact ⟨⟨⟨fun g hg => (gateFacts x valid g hg).1, len⟩, (List.nodup_iff_length_dedup_eq.mp uniq).trans len⟩,
    fun g hg => (gateFacts x valid g hg).2⟩

private def describeAxis (x : StrongSperner.Instance) (values : List Value) (i : Nat) : AxisTrace :=
  ⟨axisRoots x values i, (votes x i).map (Gate.read values), (closedAxis x i).pins.map (Gate.read values)⟩

private theorem describeAxis_roots (x : StrongSperner.Instance) (values : List Value) :
    ((List.range x.axes.length).map (describeAxis x values)).map AxisTrace.roots =
      (List.range x.axes.length).map (axisRoots x values) := by
  simp only [List.map_map, Function.comp_def, describeAxis]

private theorem pure_goodColumn (x : StrongSperner.Instance) (values : List Value) (col : Nat)
    (good : col ∈ goodColumns x ((List.range x.axes.length).map (describeAxis x values))) : PureColumn x values col := by
  have clean := (List.mem_filter.mp good).2
  simp only [Bool.not_eq_true'] at clean
  intro axis ha t ht
  have occurs : t ∈ ((List.range x.axes.length).map (describeAxis x values)).flatMap AxisTrace.roots :=
    List.mem_flatMap.mpr ⟨describeAxis x values axis, List.mem_map.mpr ⟨axis, List.mem_range.mpr ha, rfl⟩, ht⟩
  intro bad
  have : impureColumn ((List.range x.axes.length).map (describeAxis x values)) col = true :=
    List.any_eq_true.mpr ⟨t, occurs, by rw [bad]; rfl⟩
  rw [this] at clean
  contradiction

private theorem trace_labels (x : StrongSperner.Instance) (values : List Value) (valid : x.valid = true)
    (accepted : ∀ g ∈ labelBank x, g.accepts values = true) :
    LabelsCorrect x ((List.range x.axes.length).map (describeAxis x values)) := by
  intro i hi col hcol
  have axisBound : i < x.axes.length := by simpa only [List.length_map, List.length_range] using hi
  have colBound := List.mem_range.mp (List.mem_filter.mp hcol).1
  have stage := labelColumn_correct x values col (columnStart x col) i valid colBound axisBound
    (pure_goodColumn x values col hcol) (fun g hg => accepted g (List.mem_flatMap.mpr
      ⟨col, List.mem_range.mpr colBound, hg⟩))
  have point : candidatePoint ((List.range x.axes.length).map (describeAxis x values)) col =
      wireColumnPoint x values col := by
    rw [candidatePoint, wireColumnPoint, describeAxis_roots]
  rw [point, List.getElem_map, List.getElem_range]
  change Gate.read ((votes x i).map (Gate.read values)) col = _
  have bound : col < (votes x i).length := (voteWidth x i).symm ▸ colBound
  rw [← vote_pin x i col axisBound colBound] at stage
  simpa only [Gate.read, pinAt, List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some,
    Option.getD_some] using stage

theorem correct (x : StrongSperner.Instance) (a : PureCircuit.Answer)
    (accepted : PureCircuit.IsSolution (build x) a) : StrongSperner.IsSolution x (recover (x, a)) := by
  by_cases valid : x.valid = true
  · cases a with
    | invalidInstance => simp [PureCircuit.IsSolution, PureCircuit.check, build_valid x valid] at accepted
    | assignment values =>
      simp only [PureCircuit.IsSolution, PureCircuit.check, Bool.and_eq_true, List.all_eq_true] at accepted
      have all : ∀ g ∈ (build x).gates, g.accepts values = true := accepted.2
      let axes := (List.range x.axes.length).map (describeAxis x values)
      have dimension : axes.length = x.axes.length := by simp [axes]
      have wired (i : Nat) (hi : i < axes.length) : axes[i].roots = axisRoots x values i := by
        simp only [axes, List.getElem_map, List.getElem_range, describeAxis]
      have checked (trace : AxisTrace) (member : trace ∈ axes) : trace.Checked x := by
        obtain ⟨axis, ha, rfl⟩ := List.mem_map.mp member
        have idx := List.mem_range.mp ha
        exact closeAxis_checked x axis (closeStart x axis) (votes x axis) values valid idx
          (votes_ready x axis idx) (votes_unique x axis) (voteWidth x axis)
          (fun g hg => all g (List.mem_append_left _ hg))
          (fun g hg => all g (List.mem_append_right _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨axis, ha, hg⟩))))
      have labels := trace_labels x values valid (fun g hg => all g
        (List.mem_append_right _ (List.mem_append_left _ hg)))
      simpa only [recover, valid, ite_true] using recovered_witness x values axes valid dimension wired checked labels
  · cases a <;> simp [recover, StrongSperner.IsSolution, StrongSperner.check, valid]

ptime_encoding recoveryEncoding : StrongSperner.Instance × PureCircuit.Answer

ptime_compile_compact [build, recover]

end TFNP.StrongSpernerToPureCircuit

namespace TFNP

open PTime.Encoding StrongSpernerToPureCircuit in
def strongSpernerToPureCircuitReduction : Reduction StrongSperner.problem PureCircuit.problem :=
  Reduction.ofCompiled build recover ⟨build_tm_certificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (StrongSperner.Instance.binaryEncoding.encode x ++
        (PureCircuit.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
