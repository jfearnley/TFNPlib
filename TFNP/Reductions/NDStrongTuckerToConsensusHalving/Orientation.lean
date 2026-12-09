import TFNP.Reductions.NDStrongTuckerToConsensusHalving.BooleanSimulation
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.SampleProximity

/-! # Reconciling the signs of the reliable copies -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

theorem Layout.orientation_of_full_budget {layout : Layout} {cuts : List Rational} {copy : Nat}
    (copyFits : copy < layout.copies) (positive : 0 < layout.length)
    (ordered : orderedCuts Rational.zero cuts = true)
    (enough : ∀ i < layout.copies, 2 * layout.gates ≤ (layout.scaleCuts cuts).countP (layout.circuitSection i).contains)
    (budget : cuts.length ≤ layout.copies * (2 * layout.gates) + layout.dimensions)
    (full : (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) = layout.dimensions) :
    layout.copyOrientation copy cuts = (layout.dimensions % 2 == 0) := by
  have ⟨allCovered, exactCount⟩ := layout.exhaustedCuts enough budget full
  have ⟨den, _⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  let start := layout.gatePosition copy 0
  have inInput : layout.inputLength ≤ start := Nat.le_add_right ..
  have before (i : Nat) (earlier : i < copy) : (layout.circuitSection i).2 ≤ start :=
    layout.circuitSections_disjoint earlier
  have after (i : Nat) (later : copy ≤ i) : start ≤ (layout.circuitSection i).1 := by
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right layout.gates later)) layout.inputLength
  have cnt (i : Nat) (mem : i ∈ List.range copy) :
      (layout.scaleCuts cuts).countP (layout.circuitSection i).contains = 2 * layout.gates :=
    exactCount i ((List.mem_range.mp mem).trans copyFits)
  have measure : ((List.range copy).map fun i => (layout.scaleCuts cuts).countP (layout.circuitSection i).contains).sum =
      copy * (2 * layout.gates) := by
    rw [List.map_congr_left cnt]
    simp [List.map_const', List.sum_replicate]
  have same (p : Rat) (mem : p ∈ layout.scaleCuts cuts) :
      (layout.prefixSections copy).any (·.contains p) = decide (p ≤ (start : Rat)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · intro yes
      simp only [Layout.prefixSections, List.any_cons, List.any_map, Function.comp_def, Bool.or_eq_true,
        List.any_eq_true, List.mem_range] at yes
      rcases yes with input | ⟨i, iFits, circ⟩
      · simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at input
        exact input.2.le.trans (by exact_mod_cast inInput)
      · simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at circ
        exact circ.2.le.trans (by exact_mod_cast before i iFits)
    · intro small
      have covered := allCovered p mem
      simp only [Layout.prefixSections, List.any_cons, List.any_map, Function.comp_def, Bool.or_eq_true,
        List.any_eq_true, List.mem_range] at covered ⊢
      rcases covered with input | ⟨i, _, circ⟩
      · exact Or.inl input
      · refine Or.inr ⟨i, ?_, circ⟩
        by_contra later
        simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at circ
        have separated : (start : Rat) ≤ ((layout.circuitSection i).1 : Rat) := by
          exact_mod_cast after i (Nat.le_of_not_gt later)
        exact (not_lt_of_ge small) (separated.trans_lt circ.1)
  have count : (layout.scaleCuts cuts).countP (fun p => (layout.prefixSections copy).any (·.contains p)) =
      (layout.scaleCuts cuts).countP (fun p => p ≤ (start : Rat)) :=
    List.countP_congr (fun p mem => Bool.eq_iff_iff.mp (same p mem))
  change layout.signAfter start cuts = _
  rw [layout.signAfter_eq positive start cuts (fun p mem => den p (List.mem_append_left _ mem)), ← count,
    layout.prefixSections_count, full, measure]
  have parity : (layout.dimensions + copy * (2 * layout.gates)) % 2 = layout.dimensions % 2 := by
    rw [show copy * (2 * layout.gates) = (copy * layout.gates) * 2 by ac_rfl]
    omega
  rw [parity]

def Layout.rowSection (layout : Layout) (row : Nat) : CutSection :=
  (row * layout.rowLength * layout.copies, (row + 1) * layout.rowLength * layout.copies)

theorem Layout.uncutRow {layout : Layout} {cuts : List Rational}
    (spare : (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) < layout.dimensions) :
    ∃ row < layout.dimensions, ∀ p ∈ layout.scaleCuts cuts, (layout.rowSection row).contains p = false := by
  let input := (layout.scaleCuts cuts).filter (CutSection.contains (0, layout.inputLength))
  let rows := List.range layout.dimensions
  let regions := rows.map (fun k => (layout.rowSection k).contains)
  have disjoint : regions.Pairwise (fun p q => ∀ x, p x = true → q x = false) := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp
    intro a b order p aMem
    have apart : (layout.rowSection a).2 ≤ (layout.rowSection b).1 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt order))
    exact Bool.eq_false_iff.mpr (fun bMem => CutSection.separated apart p aMem bMem)
  have total := sum_occupancies_le regions input disjoint
  by_contra absent
  push Not at absent
  have one (row : Nat) (fits : row < layout.dimensions) : 1 ≤ input.countP (layout.rowSection row).contains := by
    obtain ⟨p, member, hit⟩ := absent row fits
    apply Nat.succ_le_of_lt
    apply List.countP_pos_iff.mpr
    have inside : (layout.rowSection row).2 ≤ layout.inputLength :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt fits))
    have present : (layout.rowSection row).contains p = true := Bool.eq_true_of_not_eq_false hit
    exact ⟨p, List.mem_filter.mpr ⟨member, CutSection.contains_of_refines (Nat.zero_le _) inside present⟩, present⟩
  have lower (ks : List Nat) (valid : ∀ k ∈ ks, k < layout.dimensions) :
      ks.length ≤ (ks.map fun k => input.countP (layout.rowSection k).contains).sum := by
    induction ks with
    | nil => simp
    | cons k rest ih =>
      have current := one k (valid k List.mem_cons_self)
      have later := ih (fun i mem => valid i (List.mem_cons_of_mem _ mem))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have contradiction := (lower rows (fun _ member => List.mem_range.mp member)).trans
    (by simpa only [regions, List.map_map, Function.comp_def] using total)
  simp only [rows, List.length_range, input, ← List.countP_eq_length_filter] at contradiction
  omega

private theorem Layout.uncutRow_constant {layout : Layout} {row : Nat} {cuts : List Rational}
    (positive : 0 < layout.length)
    (ordered : orderedCuts Rational.zero cuts = true)
    (uncut : ∀ p ∈ layout.scaleCuts cuts, (layout.rowSection row).contains p = false) :
    ∃ bit : Bool, ∀ copy < layout.copies,
      layout.sampleRow copy row cuts = List.replicate layout.rowLength bit := by
  let region := layout.rowSection row
  have gap (p : Rat) (mem : p ∈ layout.scaleCuts cuts) : ¬ ((region.1 : Rat) < p ∧ p < (region.2 : Rat)) := by
    intro inside
    have yes : region.contains p = true := by simpa only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] using inside
    simp only [region, uncut p mem, Bool.false_eq_true] at yes
  obtain ⟨before, after, split, low, high⟩ := splitCutsAtGap _ region.1 region.2 (layout.scaledCuts_ordered ordered) gap
  have ⟨den, _⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  refine ⟨before.length % 2 == 0, fun copy copyFits => ?_⟩
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp [Layout.sampleRow], ?_⟩
  intro bit member
  obtain ⟨c, belongs, rfl⟩ := List.mem_map.mp member
  have colFits : c < layout.rowLength := List.mem_range.mp belongs
  let pos := layout.inputPosition copy row c
  have starts : region.1 ≤ pos := by
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have ends : pos < region.2 := by
    have blocks : row * layout.rowLength + c + 1 ≤ (row + 1) * layout.rowLength := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have scaled := Nat.mul_le_mul_right layout.copies blocks
    rw [Nat.add_mul, Nat.one_mul] at scaled
    change pos < (row + 1) * layout.rowLength * layout.copies
    dsimp [pos, Layout.inputPosition]
    omega
  rw [layout.signAfter_eq positive _ cuts (fun p mem => den p (List.mem_append_left _ mem)), split, List.countP_append]
  have first : before.countP (fun p => p ≤ (pos : Rat)) = before.length := by
    exact List.countP_eq_length.mpr fun p mem => decide_eq_true ((low p mem).trans (by exact_mod_cast starts))
  have last : after.countP (fun p => p ≤ (pos : Rat)) = 0 := by
    exact List.countP_eq_zero.mpr fun p mem denied =>
      (not_lt_of_ge ((high p mem).trans (of_decide_eq_true denied))) (by exact_mod_cast ends)
  rw [first, last, Nat.add_zero]

private theorem roundedRow_mem {width dims : Nat} (axes : List Nat) (bits : Bits) (row : Nat)
    (fits : row < axes.length) :
    roundRow dims ((bits.drop (row * width)).take width) ∈ roundRows width dims axes bits := by
  induction axes generalizing bits row with
  | nil => simp at fits
  | cons bound rest ih =>
    cases row with
    | zero => simp [roundRows]
    | succ row =>
      apply List.mem_cons_of_mem
      simpa only [List.drop_drop, Nat.succ_mul, Nat.add_comm] using
        ih (bits.drop width) row (Nat.lt_of_succ_lt_succ fits)

private theorem roundRow_constant (dims : Nat) (bit : Bool) :
    roundRow dims (List.replicate (7 * rowResolution dims) bit) = if bit then 7 else 0 := by
  have r := rowResolution_pos dims
  have d : 0 < 2 * rowResolution dims := by omega
  cases bit with
  | false =>
    change roundCount _ ((List.replicate (7 * rowResolution dims) false).count true) = 0
    rw [List.count_replicate]
    change roundCount (rowResolution dims) 0 = 0
    exact Nat.div_eq_of_lt (by omega)
  | true =>
    have count : (List.replicate (7 * rowResolution dims) true).count true = 7 * rowResolution dims := by simp
    change roundCount _ _ = 7
    rw [roundCount, count, show rowResolution dims + 2 * (7 * rowResolution dims) =
      rowResolution dims + 2 * rowResolution dims * 7 by ring, Nat.add_mul_div_left _ _ d,
      Nat.div_eq_of_lt (show rowResolution dims < 2 * rowResolution dims by omega), Nat.zero_add]

theorem Layout.samples_on_boundary {layout : Layout} {x : Instance} {cuts : List Rational}
    (dimensions : layout.dimensions = x.bounds.length) (positive : 0 < layout.length)
    (ordered : orderedCuts Rational.zero cuts = true)
    (spare : (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) < layout.dimensions) :
    ∀ copy < layout.copies, ∃ k ∈ roundedCoordinates x (layout.samples copy cuts), k = 0 ∨ k = 7 := by
  obtain ⟨row, rowFits, uncut⟩ := layout.uncutRow spare
  obtain ⟨bit, constant⟩ := layout.uncutRow_constant positive ordered uncut
  intro copy copyFits
  have width : layout.rowLength = rowWidth x := by simp [Layout.rowLength, rowWidth, dimensions]
  have has := roundedRow_mem (width := rowWidth x) (dims := x.bounds.length) x.bounds (layout.samples copy cuts) row
    (dimensions ▸ rowFits)
  rw [← width, layout.read_sampleRow copy row cuts rowFits, constant copy copyFits, width,
    show rowWidth x = 7 * rowResolution x.bounds.length by rfl, roundRow_constant] at has
  exact ⟨_, has, by cases bit <;> simp⟩

end TFNP.NDStrongTucker
