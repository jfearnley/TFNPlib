import TFNP.Reductions.NDStrongTuckerToConsensusHalving.ReliableCopies
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Sampling
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.SampleAnswers

/-! # Each disagreement between two sample rows uses an input cut -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

def Layout.columnSection (layout : Layout) (row column : Nat) : CutSection :=
  let start := layout.inputPosition 0 row column
  (start, start + layout.copies)

private theorem sameSample_of_no_column_cut {layout : Layout} {a b row column : Nat} {cuts : List Rational}
    (aFits : a < layout.copies) (bFits : b < layout.copies) (rowFits : row < layout.dimensions)
    (columnFits : column < layout.rowLength) (ordered : orderedCuts Rational.zero cuts = true)
    (gap : ∀ p ∈ layout.scaleCuts cuts, (layout.columnSection row column).contains p ≠ true) :
    layout.signAfter (layout.inputPosition a row column) cuts = layout.signAfter (layout.inputPosition b row column) cuts := by
  let start := layout.inputPosition 0 row column
  have position (copy : Nat) : layout.inputPosition copy row column = start + copy := by simp [start, Layout.inputPosition]
  have fits := layout.inputPosition_lt aFits rowFits columnFits
  have positive : 0 < layout.length := fits.pos.trans_le (Nat.le_add_right ..)
  have ⟨den, _⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  have uncut (p : Rat) (mem : p ∈ layout.scaleCuts cuts) :
      ¬ ((start : Rat) < p ∧ p < (start : Rat) + layout.copies) := by
    intro inside
    apply gap p mem
    simp only [CutSection.contains, Layout.columnSection, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_add]
    exact inside
  obtain ⟨before, after, eq, lower, upper⟩ := splitCutsAtGap _ start ((start : Rat) + layout.copies)
    (layout.scaledCuts_ordered ordered) uncut
  have sign (copy : Nat) (copyFits : copy < layout.copies) :
      layout.signAfter (layout.inputPosition copy row column) cuts = (before.length % 2 == 0) := by
    rw [layout.signAfter_eq positive _ cuts (fun p mem => den p (List.mem_append_left _ mem)), position, eq, List.countP_append]
    have first : before.countP (fun p => p ≤ ((start + copy : Nat) : Rat)) = before.length := by
      apply List.countP_eq_length.mpr
      intro p mem
      exact decide_eq_true ((lower p mem).trans (by exact_mod_cast Nat.le_add_right start copy))
    have last : after.countP (fun p => p ≤ ((start + copy : Nat) : Rat)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro p mem bad
      have stop := upper p mem
      have before := of_decide_eq_true bad
      have copyLimit : (copy : Rat) < layout.copies := by exact_mod_cast copyFits
      push_cast at before
      linarith
    rw [first, last, Nat.add_zero]
  exact (sign a aFits).trans (sign b bFits).symm

private theorem Layout.columnSection_order {layout : Layout} {row i j : Nat} (order : i < j) :
    (layout.columnSection row i).2 ≤ (layout.columnSection row j).1 := by
  have h := Nat.mul_le_mul_right layout.copies (Nat.add_le_add_left (Nat.succ_le_of_lt order) (row * layout.rowLength))
  simp only [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul] at h
  simpa [Layout.columnSection, Layout.inputPosition, Nat.add_mul] using h

private theorem Layout.columnSection_inside {layout : Layout} {row column : Nat} (positive : 0 < layout.copies)
    (rowFits : row < layout.dimensions) (colFits : column < layout.rowLength) :
    (layout.columnSection row column).2 ≤ layout.inputLength := by
  have last : layout.copies - 1 < layout.copies := Nat.sub_lt positive Nat.one_pos
  have inside := layout.inputPosition_lt last rowFits colFits
  simp only [Layout.columnSection, Layout.inputPosition, Nat.add_zero] at inside ⊢
  omega

private theorem disagreements_maps {α : Type} (columns : List α) (f g : α → Bool) :
    disagreements (columns.map f) (columns.map g) = columns.countP (fun i => f i != g i) := by
  induction columns with
  | nil => rfl
  | cons column rest ih =>
    simp only [List.map_cons, disagreements, List.zip_cons_cons, List.filter_cons, List.countP_cons] at ih ⊢
    split <;> simp_all

theorem Layout.sampleRow_disagreements {layout : Layout} {a b row : Nat} {cuts : List Rational}
    (aFits : a < layout.copies) (bFits : b < layout.copies) (rowFits : row < layout.dimensions)
    (ordered : orderedCuts Rational.zero cuts = true)
    (budget : (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) ≤ layout.dimensions) :
    disagreements (layout.sampleRow a row cuts) (layout.sampleRow b row cuts) ≤ layout.dimensions := by
  let mismatch (column : Nat) := layout.signAfter (layout.inputPosition a row column) cuts !=
    layout.signAfter (layout.inputPosition b row column) cuts
  let columns := (List.range layout.rowLength).filter mismatch
  let regions := columns.map (fun column => (layout.columnSection row column).contains)
  let inputCuts := (layout.scaleCuts cuts).filter (CutSection.contains (0, layout.inputLength))
  have fromColumns : ∀ c ∈ columns, c < layout.rowLength ∧ mismatch c = true := by
    intro c member
    obtain ⟨inside, differs⟩ := List.mem_filter.mp member
    exact ⟨List.mem_range.mp inside, differs⟩
  have each (c : Nat) (member : c ∈ columns) : 1 ≤ inputCuts.countP (layout.columnSection row c).contains := by
    obtain ⟨within, differs⟩ := fromColumns c member
    apply Nat.succ_le_of_lt
    apply List.countP_pos_iff.mpr
    by_contra absent
    have gap (p : Rat) (mem : p ∈ layout.scaleCuts cuts) : (layout.columnSection row c).contains p ≠ true := by
      intro inside
      have limit := layout.columnSection_inside aFits.pos rowFits within
      have input := CutSection.contains_of_refines (outer := (0, layout.inputLength)) (Nat.zero_le _) limit inside
      exact absent ⟨p, List.mem_filter.mpr ⟨mem, input⟩, inside⟩
    have eq := sameSample_of_no_column_cut aFits bFits rowFits within ordered gap
    simp [mismatch, eq] at differs
  have apart : regions.Pairwise (fun p q => ∀ x, p x = true → q x = false) := by
    apply List.pairwise_map.mpr
    have colOrder : columns.Pairwise (· < ·) := List.pairwise_lt_range.sublist List.filter_sublist
    apply colOrder.imp
    intro i j order p hi
    apply Bool.eq_false_iff.mpr
    intro hj
    have gap : ((layout.columnSection row i).2 : Rat) ≤ (layout.columnSection row j).1 := by
      exact_mod_cast layout.columnSection_order order
    simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at hi hj
    exact not_lt_of_ge (hi.2.trans_le gap).le hj.1
  have sumBound := sum_occupancies_le regions inputCuts apart
  have onePer (cs : List Nat) (ok : ∀ c ∈ cs, 1 ≤ inputCuts.countP (layout.columnSection row c).contains) :
      cs.length ≤ (cs.map (fun c => inputCuts.countP (layout.columnSection row c).contains)).sum := by
    induction cs with
    | nil => simp
    | cons c rest ih =>
      have hd := ok c List.mem_cons_self
      have tl := ih (fun n mem => ok n (List.mem_cons_of_mem _ mem))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have lower : columns.length ≤ inputCuts.length := (onePer columns each).trans (by
    simpa only [regions, List.map_map, Function.comp_def] using sumBound)
  have count := lower.trans (by simpa only [inputCuts, ← List.countP_eq_length_filter] using budget)
  rw [Layout.sampleRow, Layout.sampleRow, disagreements_maps, List.countP_eq_length_filter]
  exact count

theorem Layout.roundedSamples_near {x : Instance} {layout : Layout} {a b : Nat} {cuts : List Rational}
    (dimensions : layout.dimensions = x.bounds.length) (aFits : a < layout.copies) (bFits : b < layout.copies)
    (shape : validShape x = true) (ordered : orderedCuts Rational.zero cuts = true)
    (budget : (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) ≤ layout.dimensions) :
    Tucker.near x (roundedPoint x (layout.samples a cuts)) (roundedPoint x (layout.samples b cuts)) = true := by
  have width : layout.rowLength = rowWidth x := by simp [Layout.rowLength, rowWidth, dimensions]
  have size (copy : Nat) : (layout.samples copy cuts).length = (sampleAxes x).length := by
    rw [layout.sample_length, sampleAxes_length, dimensions, width]
  apply roundedPoint_near shape (size a) (size b)
  intro i inside
  have rowFits : i < layout.dimensions := dimensions.symm ▸ inside
  rw [← width, layout.read_sampleRow a _ cuts rowFits, layout.read_sampleRow b _ cuts rowFits, ← dimensions]
  exact layout.sampleRow_disagreements aFits bFits rowFits ordered budget

end TFNP.NDStrongTucker
