import TFNP.Reductions.NDStrongTuckerToConsensusHalving.GateValues
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RoundedLabel

/-! # Reading sign samples from the cut list -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

/-- A cut at the left endpoint determines the sign immediately to its right. -/
def Layout.signAfter (layout : Layout) (position : Nat) (cuts : List Rational) : Bool :=
  cuts.countP (fun p => p.le ⟨Int.ofNat position, layout.length⟩) % 2 == 0

def Layout.sampleRow (layout : Layout) (copy row : Nat) (cuts : List Rational) : Bits :=
  (List.range layout.rowLength).map fun column => layout.signAfter (layout.inputPosition copy row column) cuts

def Layout.samples (layout : Layout) (copy : Nat) (cuts : List Rational) : Bits :=
  (List.range layout.dimensions).flatMap fun row => layout.sampleRow copy row cuts

theorem Layout.sample_length (layout : Layout) (copy : Nat) (cuts : List Rational) :
    (layout.samples copy cuts).length = layout.dimensions * layout.rowLength := by
  simp [Layout.samples, Layout.sampleRow, List.length_flatMap, List.map_const', List.sum_replicate]

theorem Layout.sampleRow_length (layout : Layout) (copy row : Nat) (cuts : List Rational) :
    (layout.sampleRow copy row cuts).length = layout.rowLength := by
  simp [Layout.sampleRow]

ptime_source_postcondition Layout.sampleRow using Layout.sampleRow_length
ptime_source_postcondition Layout.samples using Layout.sample_length

private theorem flatMap_read_block {α β : Type} (render : α → List β) {width : Nat} (size : ∀ a, (render a).length = width)
    (rows : List α) (index : Nat) (inside : index < rows.length) :
    ((rows.flatMap render).drop (index * width)).take width = render rows[index] := by
  induction rows generalizing index with
  | nil => simp at inside
  | cons row rest ih =>
    cases index with
    | zero => simp only [List.flatMap_cons, Nat.zero_mul, List.drop_zero, List.getElem_cons_zero, List.take_left' (size row)]
    | succ i =>
      have sub : i < rest.length := Nat.lt_of_succ_lt_succ inside
      simp only [List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
      rw [Nat.add_comm (i * width) width, ← List.drop_drop, List.drop_left' (size row)]
      exact ih i sub

theorem Layout.read_sampleRow (layout : Layout) (copy row : Nat) (cuts : List Rational) (rowFits : row < layout.dimensions) :
    ((layout.samples copy cuts).drop (row * layout.rowLength)).take layout.rowLength = layout.sampleRow copy row cuts := by
  have inside : row < (List.range layout.dimensions).length := by simpa using rowFits
  simpa only [Layout.samples, List.getElem_range] using
    flatMap_read_block (fun i => layout.sampleRow copy i cuts) (fun i => by simp [Layout.sampleRow])
      (List.range layout.dimensions) row inside

theorem Layout.signAfter_eq {layout : Layout} (positive : 0 < layout.length) (position : Nat) (cuts : List Rational)
    (denominators : ∀ p ∈ cuts, 0 < p.denominator) :
    layout.signAfter position cuts = ((layout.scaleCuts cuts).countP (fun p => p ≤ (position : Rat)) % 2 == 0) := by
  let center : Rational := ⟨Int.ofNat position, layout.length⟩
  have centerPos : 0 < center.denominator := positive
  have value : center.toRat = (position : Rat) / (layout.length : Rat) := by
    rw [Rational.toRat_eq_div]
    simp [center]
  have scale : (0 : Rat) < layout.length := by exact_mod_cast positive
  have tests (p : Rational) (inside : p ∈ cuts) : (p.le center) = decide (p.toRat * layout.length ≤ (position : Rat)) := by
    rw [Bool.eq_iff_iff, Rational.le_iff_of_pos (denominators p inside) centerPos, value, decide_eq_true_eq]
    exact le_div_iff₀ scale
  unfold Layout.signAfter Layout.scaleCuts
  rw [List.countP_map]
  congr 2
  exact List.countP_congr fun p inside => Bool.eq_iff_iff.mp (tests p inside)

theorem Layout.samplePure {layout : Layout} {copy row column : Nat} {cuts : List Rational}
    (copyFits : copy < layout.copies) (rowFits : row < layout.dimensions) (columnFits : column < layout.rowLength)
    (ordered : orderedCuts Rational.zero cuts = true)
    (uncut : ∀ p ∈ layout.scaleCuts cuts,
      ¬ ((layout.inputPosition copy row column : Rat) < p ∧ p < (layout.inputPosition copy row column : Rat) + 1)) :
    signedUnit (layout.inputPosition copy row column) (layout.scaleCuts cuts) =
      signValue (layout.signAfter (layout.inputPosition copy row column) cuts) := by
  let position := layout.inputPosition copy row column
  have fits := layout.inputPosition_lt copyFits rowFits columnFits
  have positive : 0 < layout.length := fits.pos.trans_le (Nat.le_add_right ..)
  have ⟨den, _⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  have sorted := layout.scaledCuts_ordered ordered
  obtain ⟨before, after, eq, lower, upper⟩ := splitCutsAtGap _ position (position + 1) sorted uncut
  rw [layout.signAfter_eq positive position cuts (fun p mem => den p (List.mem_append_left _ mem)), eq,
    signedUnit_noCut position before after lower upper, List.countP_append]
  have allBefore : before.countP (fun p => p ≤ (position : Rat)) = before.length :=
    List.countP_eq_length.mpr fun p mem => decide_eq_true (lower p mem)
  have noneAfter : after.countP (fun p => p ≤ (position : Rat)) = 0 :=
    List.countP_eq_zero.mpr fun p mem h => by linarith [upper p mem, of_decide_eq_true h]
  rw [allBefore, noneAfter, Nat.add_zero]

end TFNP.NDStrongTucker
