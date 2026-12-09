import TFNP.Reductions.NDStrongTuckerToConsensusHalving.ReliableCopies
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Sampling

/-! # The two cuts per gate preserve the orientation of a reliable copy -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

theorem Layout.gatePosition_succ (layout : Layout) (copy index : Nat) :
    layout.gatePosition copy (index + 1) = layout.gatePosition copy index + 4 := by
  unfold Layout.gatePosition
  rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one, Nat.add_assoc]

private theorem gateWindow_partition {layout : Layout} {copy index : Nat} {cuts : List Rational}
    (next : index + 1 < layout.gates)
    (inside : ∀ p ∈ layout.scaleCuts cuts, (layout.circuitSection copy).contains p = true →
      ∃ region ∈ layout.circuitSections copy, region.contains p = true)
    (p : Rat) (mem : p ∈ layout.scaleCuts cuts) :
    ((layout.gatePosition copy index : Rat) < p ∧ p ≤ (layout.gatePosition copy index : Rat) + 4) ↔
      (layout.gateSections copy index).any (fun region => region.contains p) = true := by
  let start := layout.gatePosition copy index
  constructor
  · intro ⟨lo, hi⟩
    have lBound := gatePosition_mono layout copy (Nat.zero_le index)
    have pStart : (layout.gatePosition copy 0 : Rat) < p := (show (layout.gatePosition copy 0 : Rat) ≤ start by
      exact_mod_cast lBound).trans_lt lo
    have pStop : p < (layout.gatePosition copy layout.gates : Rat) := hi.trans_lt (by exact_mod_cast (show start + 4 < layout.gatePosition copy layout.gates by
      have skip := gatePosition_step (layout := layout) (copy := copy) next
      rw [layout.gatePosition_succ] at skip
      omega))
    have inCircuit : (layout.circuitSection copy).contains p = true := by
      simp [Layout.circuitSection, CutSection.contains, pStart, pStop]
    obtain ⟨region, regionMem, placed⟩ := inside p mem inCircuit
    obtain ⟨gate, _, gateMem⟩ := List.mem_flatMap.mp regionMem
    have interval : (layout.gatePosition copy gate : Rat) < p ∧ p < (layout.gatePosition copy gate : Rat) + 4 := by
      simp only [Layout.gateSections, List.mem_cons, List.not_mem_nil, or_false] at gateMem
      rcases gateMem with rfl | rfl <;> simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at placed <;>
        push_cast at placed <;> constructor <;> linarith [placed.1, placed.2]
    have same : gate = index := by
      rcases lt_trichotomy gate index with before | same | after
      · have order := gatePosition_step (layout := layout) (copy := copy) before
        have orderRat : (layout.gatePosition copy gate : Rat) + 4 ≤ start := by exact_mod_cast order
        linarith [interval.2]
      · exact same
      · have order := gatePosition_step (layout := layout) (copy := copy) after
        have orderRat : (start : Rat) + 4 ≤ layout.gatePosition copy gate := by exact_mod_cast order
        linarith [interval.1]
    subst gate
    exact List.any_eq_true.mpr ⟨region, gateMem, placed⟩
  · intro inGate
    obtain ⟨region, regionMem, placed⟩ := List.any_eq_true.mp inGate
    simp only [Layout.gateSections, List.mem_cons, List.not_mem_nil, or_false] at regionMem
    rcases regionMem with rfl | rfl <;> simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at placed <;>
      push_cast at placed <;> constructor <;> linarith [placed.1, placed.2]

theorem Layout.reliable_gateOrientation {layout : Layout} {cuts : List Rational} {copy index : Nat}
    (reliable : copy ∈ layout.reliableCopies cuts) (fits : index < layout.gates)
    (ordered : orderedCuts Rational.zero cuts = true)
    (found : ∀ region ∈ layout.circuitSections copy, ∃ cut ∈ layout.scaleCuts cuts, region.contains cut = true) :
    layout.signAfter (layout.gatePosition copy index) cuts = layout.signAfter (layout.gatePosition copy 0) cuts := by
  have ⟨_, exactCuts, located⟩ := layout.reliableCopy_exact reliable found
  obtain ⟨inRange, _⟩ := List.mem_filter.mp reliable
  have copyFits : copy < layout.copies := List.mem_range.mp inRange
  have lengthPos : 0 < layout.length := by
    have positive := (layout.gatePosition_fits copyFits fits).2
    omega
  have den := (orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered).1
  have sign_step (i : Nat) (next : i + 1 < layout.gates) :
      layout.signAfter (layout.gatePosition copy (i + 1)) cuts = layout.signAfter (layout.gatePosition copy i) cuts := by
    let start := layout.gatePosition copy i
    let after (p : Rat) : Bool := p ≤ (start : Rat) + 4
    let before (p : Rat) : Bool := p ≤ (start : Rat)
    let scaled := layout.scaleCuts cuts
    have subset (p : Rat) (_ : p ∈ scaled) (atStart : before p = true) : after p = true := by
      apply decide_eq_true
      have earlier : p ≤ (start : Rat) := of_decide_eq_true atStart
      linarith
    have identity : scaled.countP (fun p => after p && !before p) =
        scaled.countP (fun p => (layout.gateSections copy i).any (fun area => area.contains p)) := by
      apply List.countP_congr
      intro p mem
      simpa only [after, before, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
        not_le, and_comm] using gateWindow_partition next located p mem
    have together := countP_partition scaled subset
    have gateMember (region : CutSection) (h : region ∈ layout.gateSections copy i) :
        region ∈ layout.circuitSections copy :=
      List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), h⟩
    let first : CutSection := (start, start + 3)
    let last : CutSection := (start + 3, start + 4)
    have union := countP_disjoint_or (p := first.contains) (q := last.contains) scaled (by
      intro p _ left
      apply Bool.eq_false_iff.mpr
      intro right
      simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at left right
      exact (not_lt_of_ge left.2.le) right.1)
    have firstCount := exactCuts first (gateMember _ (by simp [first, Layout.gateSections, start]))
    have lastCount := exactCuts last (gateMember _ (by simp [last, Layout.gateSections, start]))
    change scaled.countP first.contains = 1 at firstCount
    change scaled.countP last.contains = 1 at lastCount
    rw [identity] at together
    change scaled.countP after = scaled.countP before + scaled.countP (fun p => first.contains p || (last.contains p || false)) at together
    simp only [Bool.or_false, union, firstCount, lastCount] at together
    rw [layout.signAfter_eq lengthPos _ cuts (fun p mem => den p (List.mem_append_left _ mem)),
      layout.signAfter_eq lengthPos _ cuts (fun p mem => den p (List.mem_append_left _ mem)), layout.gatePosition_succ]
    change (scaled.countP (fun p => p ≤ ((start + 4 : Nat) : Rat)) % 2 == 0) = (scaled.countP before % 2 == 0)
    rw [show (fun p : Rat => decide (p ≤ ((start + 4 : Nat) : Rat))) = after by funext p; simp [after], together]
    congr 1
    omega
  induction index with
  | zero => rfl
  | succ i ih => exact (sign_step i fits).trans (ih (by omega))

theorem Layout.reliable_gateCut {layout : Layout} {copy index : Nat} {cuts : List Rational}
    (reliable : copy ∈ layout.reliableCopies cuts) (fits : index < layout.gates)
    (ordered : orderedCuts Rational.zero cuts = true)
    (found : ∀ region ∈ layout.circuitSections copy, ∃ cut ∈ layout.scaleCuts cuts, region.contains cut = true) :
    let start := layout.gatePosition copy index
    ∃ before cut after, layout.scaleCuts cuts = before ++ cut :: after ∧
      (∀ p ∈ before, p ≤ (start : Rat)) ∧ (∀ p ∈ after, (start : Rat) + 3 ≤ p) ∧
      (before.length % 2 == 0) = layout.signAfter (layout.gatePosition copy 0) cuts := by
  let start := layout.gatePosition copy index
  have ⟨_, each, _⟩ := layout.reliableCopy_exact reliable found
  have gateMem : (start, start + 3) ∈ layout.circuitSections copy :=
    List.mem_flatMap.mpr ⟨index, List.mem_range.mpr fits, List.mem_cons_self⟩
  have one : (layout.scaleCuts cuts).countP (fun p => (start : Rat) < p && p < (start : Rat) + 3) = 1 := by
    have contains : CutSection.contains (start, start + 3) = fun p => (start : Rat) < p && p < (start : Rat) + 3 := by
      funext p
      simp [CutSection.contains]
    rw [← contains]
    exact each _ gateMem
  obtain ⟨before, cut, after, eq, above, _, lower, upper⟩ :=
    splitSingleCut _ start (start + 3) (layout.scaledCuts_ordered ordered) one
  refine ⟨before, cut, after, eq, lower, upper, ?_⟩
  have copyFits := List.mem_range.mp (List.mem_filter.mp reliable).1
  have bound := (layout.gatePosition_fits copyFits fits).2
  have lengthPos : 0 < layout.length := by omega
  have den := (orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered).1
  rw [← layout.reliable_gateOrientation reliable fits ordered found, layout.signAfter_eq lengthPos _ cuts
    (fun p mem => den p (List.mem_append_left _ mem)), eq, List.countP_append]
  have first : before.countP (fun p => p ≤ (start : Rat)) = before.length :=
    List.countP_eq_length.mpr fun p mem => decide_eq_true (lower p mem)
  have last : (cut :: after).countP (fun p => p ≤ (start : Rat)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro p mem yes
    rcases List.mem_cons.mp mem with rfl | mem
    · exact not_le_of_gt above (of_decide_eq_true yes)
    · linarith [upper p mem, of_decide_eq_true yes]
  rw [first, last, Nat.add_zero]

end TFNP.NDStrongTucker
