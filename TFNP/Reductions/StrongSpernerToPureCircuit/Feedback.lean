import TFNP.Problems.StrongSperner.Extraction
import TFNP.Reductions.StrongSpernerToPureCircuit.Selection

/-!
# Recovering a StrongSperner witness from the circuit stages

Use one root per unary bit and enough purification copies to leave room for
spaced selection even after accounting for every possibly impure column.
If the pure columns all produce the same sign on some axis, the feedback
forces that axis to the boundary with the opposite sign.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Lemmas 3.2–3.6 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.StrongSpernerToPureCircuit

open PureCircuit PureCircuit.PurificationTree StrongSperner

/-- Counts from zero through `side.length - 1` need this many unary bits. -/
def coordWidth (x : StrongSperner.Instance) : Nat := x.side.length - 1

def impurityBudget (x : StrongSperner.Instance) : Nat := x.axes.length * coordWidth x

def selectionGap (x : StrongSperner.Instance) : Nat := impurityBudget x + 1

def copyCount (x : StrongSperner.Instance) : Nat := impurityBudget x + coordWidth x * selectionGap x

/-- Keep each selected position outside both end margins of size `impurityBudget`. -/
def selectionIndices (x : StrongSperner.Instance) : List Nat :=
  List.range' (impurityBudget x) (coordWidth x) (selectionGap x)

theorem selection_bounds (x : StrongSperner.Instance) {i : Nat} (selected : i ∈ selectionIndices x) :
    impurityBudget x ≤ i ∧ i < copyCount x - impurityBudget x := by
  obtain ⟨j, hj, address⟩ := List.mem_range'.mp selected
  have scaled := Nat.mul_le_mul_left (selectionGap x) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ, Nat.mul_comm (selectionGap x) (coordWidth x)] at scaled
  have gap : selectionGap x = impurityBudget x + 1 := rfl
  unfold copyCount
  omega

private theorem more_copies_than_impurity (x : StrongSperner.Instance) (valid : x.valid = true) :
    impurityBudget x < copyCount x := by
  simp only [StrongSperner.Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  have pos : 0 < coordWidth x := by unfold coordWidth; omega
  have many : 0 < coordWidth x * selectionGap x := Nat.mul_pos pos (Nat.succ_pos (impurityBudget x))
  unfold copyCount
  omega

def signValue (positive : Bool) : Value := if positive then .one else .zero

structure AxisTrace where
  roots : List PurificationTree
  votes : List Value
  sorted : List Value

structure AxisTrace.Checked (x : StrongSperner.Instance) (axis : AxisTrace) : Prop where
  width : axis.roots.length = coordWidth x
  purified : ∀ t ∈ axis.roots, t.leaves.length = copyCount x ∧ t.checked = true
  voteWidth : axis.votes.length = copyCount x
  sort : SortCheck axis.votes axis.sorted
  feedback : List.Forall₂ Refines
    (selectSorted axis.sorted (impurityBudget x) (coordWidth x) (selectionGap x))
    (axis.roots.map PurificationTree.value)

def impureColumn (axes : List AxisTrace) (i : Nat) : Bool :=
  (axes.flatMap AxisTrace.roots).any fun t => Gate.read t.leaves i == .indeterminate

def goodColumns (x : StrongSperner.Instance) (axes : List AxisTrace) : List Nat :=
  (List.range (copyCount x)).filter fun i => !impureColumn axes i

def candidatePoint (axes : List AxisTrace) (column : Nat) : Point :=
  columnPoint (axes.map AxisTrace.roots) column

private theorem flat_width (axes : List AxisTrace) (x : StrongSperner.Instance)
    (h : ∀ a ∈ axes, a.roots.length = coordWidth x) :
    (axes.flatMap AxisTrace.roots).length = axes.length * coordWidth x := by
  induction axes with
  | nil => simp
  | cons axis axes ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, h _ (List.mem_cons_self ..),
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), Nat.succ_mul, Nat.add_comm]

private theorem impure_count (x : StrongSperner.Instance) (axes : List AxisTrace)
    (dimension : axes.length = x.axes.length) (h : ∀ a ∈ axes, a.Checked x) :
    (List.range (copyCount x)).countP (impureColumn axes) ≤ impurityBudget x := by
  have facts (t : PurificationTree) (ht : t ∈ axes.flatMap AxisTrace.roots) :
      t.leaves.length = copyCount x ∧ t.checked = true := by
    obtain ⟨axis, ha, inAxis⟩ := List.mem_flatMap.mp ht
    exact (h axis ha).purified t inAxis
  have count := impure_columns_le (axes.flatMap AxisTrace.roots) (copyCount x)
    (fun t ht => (facts t ht).1) (fun t ht => (facts t ht).2)
  rw [flat_width axes x (fun a ha => (h a ha).width), dimension] at count
  exact count

private theorem good_count (x : StrongSperner.Instance) (axes : List AxisTrace)
    (dimension : axes.length = x.axes.length) (h : ∀ a ∈ axes, a.Checked x) :
    copyCount x - impurityBudget x ≤ (goodColumns x axes).length := by
  have complementary : (fun i => decide (¬impureColumn axes i = true)) = fun i => !impureColumn axes i := by
    funext i
    cases impureColumn axes i <;> decide
  have total := List.length_eq_countP_add_countP (impureColumn axes) (l := List.range (copyCount x))
  have budget := impure_count x axes dimension h
  rw [complementary, List.countP_eq_length_filter (p := fun i => !impureColumn axes i), List.length_range] at total
  change copyCount x = (List.range (copyCount x)).countP (impureColumn axes) + (goodColumns x axes).length at total
  omega

private theorem read_range (values : List Value) : (List.range values.length).map (Gate.read values) = values := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < values.length
  · simp [Gate.read, List.getElem?_range hi, List.getElem?_eq_getElem hi]
  · have h := Nat.le_of_not_gt hi
    have r : (List.range values.length).length ≤ i := by simpa only [List.length_range] using h
    simp only [List.getElem?_map, List.getElem?_eq_none h, List.getElem?_eq_none r, Option.map_none]

private theorem count_votes (x : StrongSperner.Instance) (axis : AxisTrace) (h : axis.Checked x)
    (v : Value) : (List.range (copyCount x)).countP (fun i => Gate.read axis.votes i == v) =
      axis.votes.count v := by
  have e := congrArg (fun ls : List Value => ls.countP (· == v)) (read_range axis.votes)
  simpa only [List.countP_map, Function.comp_def, h.voteWidth, List.count_eq_countP] using e

private theorem count_unknown_votes (x : StrongSperner.Instance) (axes : List AxisTrace)
    (axis : AxisTrace) (shape : axis.Checked x) (dimension : axes.length = x.axes.length)
    (h : ∀ a ∈ axes, a.Checked x)
    (pure : ∀ i ∈ goodColumns x axes, Gate.read axis.votes i ≠ .indeterminate) :
    axis.votes.count .indeterminate ≤ impurityBudget x := by
  rw [← count_votes x axis shape]
  apply (List.countP_mono_left (q := impureColumn axes) ?_).trans (impure_count x axes dimension h)
  intro i hi unknown
  cases eq : impureColumn axes i
  · have good : i ∈ goodColumns x axes := List.mem_filter.mpr ⟨hi, by simp [eq]⟩
    cases hv : Gate.read axis.votes i with
    | zero => rw [hv] at unknown; contradiction
    | one => rw [hv] at unknown; contradiction
    | indeterminate => exact (pure i good hv).elim
  · rfl

private theorem count_uniform_votes (x : StrongSperner.Instance) (axes : List AxisTrace)
    (axis : AxisTrace) (shape : axis.Checked x) (dimension : axes.length = x.axes.length)
    (h : ∀ a ∈ axes, a.Checked x) (v : Value)
    (same : ∀ i ∈ goodColumns x axes, Gate.read axis.votes i = v) :
    copyCount x - impurityBudget x ≤ axis.votes.count v := by
  rw [← count_votes x axis shape]
  refine (good_count x axes dimension h).trans ?_
  unfold goodColumns
  rw [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro i index pure
  rw [same i (List.mem_filter.mpr ⟨index, pure⟩)]
  cases v <;> decide

private theorem refine_unknown_count {xs ys : List Value} (h : List.Forall₂ Refines xs ys) :
    ys.countP (· == .indeterminate) ≤ xs.countP (· == .indeterminate) := by
  induction h with
  | nil => simp
  | @cons a b xs ys relation tail ih =>
    rcases relation with rfl | rfl
    · have t : (Value.indeterminate == Value.indeterminate) = true := rfl
      simp only [List.countP_cons, t, ↓reduceIte]
      split <;> omega
    · simp only [List.countP_cons]
      omega

private theorem refine_uniform {xs ys : List Value} (h : List.Forall₂ Refines xs ys)
    (v : Value) (pure : v ≠ .indeterminate) (same : ∀ a ∈ xs, a = v) : ∀ b ∈ ys, b = v := by
  induction h with
  | nil => simp
  | @cons a b xs ys relation tail ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | other
    · rw [same _ (List.mem_cons_self ..)] at relation
      exact (relation.resolve_left pure).symm
    · exact ih (fun x hx => same x (List.mem_cons_of_mem _ hx)) w other

/-- Each output of the circuit stage must agree with the actual StrongSperner
label on every column where that stage receives only pure bits. -/
def LabelsCorrect (x : StrongSperner.Instance) (axes : List AxisTrace) : Prop :=
  ∀ i (hi : i < axes.length), ∀ k ∈ goodColumns x axes,
    Gate.read axes[i].votes k = signValue ((x.signs (candidatePoint axes k))[i]?.getD false)

private theorem roots_indeterminate_le_one (x : StrongSperner.Instance) (axes : List AxisTrace)
    (dimension : axes.length = x.axes.length) (checked : ∀ a ∈ axes, a.Checked x)
    (labels : LabelsCorrect x axes) :
    ∀ a ∈ axes, a.roots.countP (fun t => t.value == .indeterminate) ≤ 1 := by
  intro axis inAxes
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp inAxes
  have ok := checked axes[i] inAxes
  have impure : axes[i].votes.count .indeterminate ≤ impurityBudget x :=
    count_unknown_votes x axes axes[i] ok dimension checked (by
      intro k good
      rw [labels i hi k good]
      cases (x.signs (candidatePoint axes k))[i]?.getD false <;> decide)
  have gap : axes[i].votes.count .indeterminate < selectionGap x := by
    unfold selectionGap
    omega
  have fits (k : Nat) (hk : k ∈ selectionIndices x) : k < axes[i].votes.length := by
    rw [ok.voteWidth]
    have upper := (selection_bounds x hk).2
    omega
  have sel := ok.sort.selected_indeterminate_le_one gap fits
  have copied := refine_unknown_count ok.feedback
  simp only [List.countP_map, Function.comp_def, ← List.count_eq_countP] at copied
  exact copied.trans sel

private theorem roots_uniform (x : StrongSperner.Instance) (axes : List AxisTrace) (axis : AxisTrace)
    (dimension : axes.length = x.axes.length) (checked : ∀ a ∈ axes, a.Checked x)
    (ok : axis.Checked x) (b : Bool)
    (unanimous : ∀ k ∈ goodColumns x axes, Gate.read axis.votes k = signValue b) :
    ∀ t ∈ axis.roots, t.value = signValue b := by
  have many := count_uniform_votes x axes axis ok dimension checked (signValue b) unanimous
  have allSelected : ∀ v ∈ selectSorted axis.sorted (impurityBudget x) (coordWidth x) (selectionGap x),
      v = signValue b := by
    cases b
    · apply ok.sort.selected_all_zero
      intro j hj
      have bound := (selection_bounds x hj).2
      change copyCount x - impurityBudget x ≤ axis.votes.count .zero at many
      omega
    · apply ok.sort.selected_all_one
      intro j hj
      have ⟨lo, hi⟩ := selection_bounds x hj
      change copyCount x - impurityBudget x ≤ axis.votes.count .one at many
      rw [ok.voteWidth]
      omega
  have nonblank : signValue b ≠ .indeterminate := by cases b <;> decide
  have allRoots := refine_uniform ok.feedback _ nonblank allSelected
  intro t ht
  exact allRoots t.value (List.mem_map.mpr ⟨t, ht, rfl⟩)

private theorem column_ones_uniform (roots : List PurificationTree) (col : Nat) (b : Bool)
    (uniform : ∀ t ∈ roots, t.value = signValue b)
    (checked : ∀ t ∈ roots, col < t.leaves.length ∧ t.checked = true) :
    columnOnes roots col = if b then roots.length else 0 := by
  have eval (t : PurificationTree) (ht : t ∈ roots) : Gate.read t.leaves col = signValue b := by
    have ⟨width, good⟩ := checked t ht
    have known : t.value ≠ .indeterminate := by rw [uniform t ht]; cases b <;> decide
    rw [Gate.read, List.getElem?_eq_getElem width, Option.getD_some]
    exact (pure_leaves t good known _ (List.getElem_mem width)).trans (uniform t ht)
  unfold columnOnes
  rw [List.countP_congr (q := fun _ => b) (by
    intro t ht
    rw [eval t ht]
    cases b <;> decide)]
  cases b <;> simp

private theorem opposite_boundary (x : StrongSperner.Instance) (axes : List AxisTrace)
    (valid : x.valid = true) (dimension : axes.length = x.axes.length)
    {i k : Nat} (hi : i < axes.length) (hk : k < copyCount x) (b : Bool)
    (ok : axes[i].Checked x) (uniform : ∀ t ∈ axes[i].roots, t.value = signValue b) :
    (x.signs (candidatePoint axes k))[i]?.getD false = !b := by
  have count := column_ones_uniform axes[i].roots k b uniform (by
    intro t ht
    have pair := ok.purified t ht
    exact ⟨pair.1.symm ▸ hk, pair.2⟩)
  have coord : ((candidatePoint axes k)[i]?.getD []).length =
      if b then coordWidth x else 0 := by
    unfold candidatePoint columnPoint
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
      List.length_replicate, count, ok.width]
  have index : i < x.axes.length := dimension ▸ hi
  unfold StrongSperner.Instance.signs
  simp only [List.getElem?_map, List.getElem?_range index, Option.map_some, Option.getD_some, coord]
  cases b
  · simp
  · have source := valid
    simp only [StrongSperner.Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at source
    have positive : coordWidth x ≠ 0 := by unfold coordWidth; omega
    have top : coordWidth x + 1 = x.side.length := by unfold coordWidth; omega
    simp [positive, top]

theorem candidatePoints_cover (x : StrongSperner.Instance) (axes : List AxisTrace)
    (valid : x.valid = true) (dimension : axes.length = x.axes.length)
    (checked : ∀ a ∈ axes, a.Checked x) (labels : LabelsCorrect x axes) :
    covers x.axes (((goodColumns x axes).map (candidatePoint axes)).map x.signs) = true := by
  apply (covers_iff x _).mpr
  intro i hi
  have inside : i < axes.length := dimension.symm ▸ hi
  have existsGood : ∃ k, k ∈ goodColumns x axes := by
    have size := good_count x axes dimension checked
    have more := more_copies_than_impurity x valid
    exact List.length_pos_iff_exists_mem.mp (by omega)
  have signOccurs (b : Bool) :
      ∃ p ∈ (goodColumns x axes).map (candidatePoint axes), (x.signs p)[i]?.getD false = b := by
    by_contra! missing
    have same (k : Nat) (hk : k ∈ goodColumns x axes) :
        (x.signs (candidatePoint axes k))[i]?.getD false = !b := by
      have opposite := missing (candidatePoint axes k) (List.mem_map.mpr ⟨k, hk, rfl⟩)
      cases b <;> cases eq : (x.signs (candidatePoint axes k))[i]?.getD false <;> simp_all
    have unanimous (k : Nat) (hk : k ∈ goodColumns x axes) :
        Gate.read axes[i].votes k = signValue (!b) := by rw [labels i inside k hk, same k hk]
    have ok := checked axes[i] (List.getElem_mem inside)
    have uniform := roots_uniform x axes axes[i] dimension checked ok (!b) unanimous
    obtain ⟨k, hk⟩ := existsGood
    have col := List.mem_range.mp (List.mem_filter.mp hk).1
    have conflict := opposite_boundary x axes valid dimension inside col (!b) ok uniform
    exact missing _ (List.mem_map.mpr ⟨k, hk, rfl⟩) (by simpa only [Bool.not_not] using conflict)
  exact ⟨signOccurs true, signOccurs false⟩

theorem feedback_witness (x : StrongSperner.Instance) (axes : List AxisTrace)
    (valid : x.valid = true) (dimension : axes.length = x.axes.length)
    (checked : ∀ a ∈ axes, a.Checked x) (labels : LabelsCorrect x axes) :
    let candidates := (goodColumns x axes).map (candidatePoint axes)
    StrongSperner.IsSolution x (.points (trimPoints (x, candidates))) := by
  have source := valid
  simp only [StrongSperner.Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at source
  have width : coordWidth x < x.side.length := by unfold coordWidth; omega
  apply trimPoints_correct x _ valid _ _ (candidatePoints_cover x axes valid dimension checked labels)
  · intro p hp
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    apply columnPoint_valid x _ (by simpa only [List.length_map] using dimension) _ k
    intro a ha
    obtain ⟨axis, inAxes, rfl⟩ := List.mem_map.mp ha
    rw [(checked axis inAxes).width]
    exact width
  · intro p hp q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have iBound := List.mem_range.mp (List.mem_filter.mp hi).1
    have jBound := List.mem_range.mp (List.mem_filter.mp hj).1
    apply columnPoint_close
    · intro a ha t ht
      obtain ⟨axis, inAxes, rfl⟩ := List.mem_map.mp ha
      rw [((checked axis inAxes).purified t ht).1]
      exact ⟨iBound, jBound⟩
    · intro a ha t ht
      obtain ⟨axis, inAxes, rfl⟩ := List.mem_map.mp ha
      exact ((checked axis inAxes).purified t ht).2
    · intro a ha
      obtain ⟨axis, inAxes, rfl⟩ := List.mem_map.mp ha
      exact roots_indeterminate_le_one x axes dimension checked labels axis inAxes

end TFNP.StrongSpernerToPureCircuit
