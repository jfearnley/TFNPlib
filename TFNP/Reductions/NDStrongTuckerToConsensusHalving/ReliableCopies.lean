import TFNP.Reductions.NDStrongTuckerToConsensusHalving.GateCutCount

/-! # Counting copies whose inputs and gate regions have no surplus cuts -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

def Layout.inputSections (layout : Layout) (copy : Nat) : List CutSection :=
  (List.range layout.dimensions).flatMap fun row => (List.range layout.rowLength).map fun column =>
    let start := layout.inputPosition copy row column
    (start, start + 1)

def Layout.copyContains (layout : Layout) (copy : Nat) (cut : Rat) : Bool :=
  (layout.circuitSection copy).contains cut || (layout.inputSections copy).any (fun region => region.contains cut)

theorem CutSection.separated {a b : CutSection} (between : a.2 ≤ b.1) (p : Rat)
    (left : a.contains p = true) (right : b.contains p = true) : False := by
  simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at left right
  have gap : (a.2 : Rat) ≤ b.1 := by exact_mod_cast between
  exact (not_lt_of_ge (left.2.trans_le gap).le) right.1

private theorem Layout.inputSection_mem {layout : Layout} {copy : Nat} {region : CutSection}
    (member : region ∈ layout.inputSections copy) :
    ∃ row < layout.dimensions, ∃ column < layout.rowLength,
      region = (layout.inputPosition copy row column, layout.inputPosition copy row column + 1) := by
  obtain ⟨row, rowMem, seen⟩ := List.mem_flatMap.mp member
  obtain ⟨column, columnMem, same⟩ := List.mem_map.mp seen
  exact ⟨row, List.mem_range.mp rowMem, column, List.mem_range.mp columnMem, same.symm⟩

private theorem Layout.inputSection_end {layout : Layout} {copy : Nat} {region : CutSection}
    (copyFits : copy < layout.copies) (member : region ∈ layout.inputSections copy) : region.2 ≤ layout.inputLength := by
  obtain ⟨row, rowFits, column, columnFits, rfl⟩ := layout.inputSection_mem member
  exact Nat.succ_le_of_lt (layout.inputPosition_lt copyFits rowFits columnFits)

private theorem Layout.inputPosition_copy {layout : Layout} {copy : Nat} (copyFits : copy < layout.copies)
    (row column : Nat) : layout.inputPosition copy row column % layout.copies = copy := by
  simp [Layout.inputPosition, Nat.add_mod, Nat.mod_eq_of_lt copyFits]

private theorem Layout.inputSections_disjoint {layout : Layout} {a b : Nat} {ra rb : CutSection}
    (aFits : a < layout.copies) (bFits : b < layout.copies) (different : a ≠ b)
    (ma : ra ∈ layout.inputSections a) (mb : rb ∈ layout.inputSections b) (p : Rat)
    (ha : ra.contains p = true) (hb : rb.contains p = true) : False := by
  obtain ⟨ar, _, ac, _, rfl⟩ := layout.inputSection_mem ma
  obtain ⟨br, _, bc, _, rfl⟩ := layout.inputSection_mem mb
  have apart : layout.inputPosition a ar ac ≠ layout.inputPosition b br bc := by
    intro eq
    exact different (by rw [← layout.inputPosition_copy aFits ar ac, ← layout.inputPosition_copy bFits br bc, eq])
  rcases lt_or_gt_of_ne apart with earlier | later
  · exact CutSection.separated (Nat.succ_le_of_lt earlier) p ha hb
  · exact CutSection.separated (Nat.succ_le_of_lt later) p hb ha

theorem Layout.circuitSections_disjoint {layout : Layout} {a b : Nat} (order : a < b) :
    (layout.circuitSection a).2 ≤ (layout.circuitSection b).1 := by
  have h := Nat.mul_le_mul_right layout.gates (Nat.succ_le_of_lt order)
  rw [Nat.succ_mul] at h
  simpa [Layout.circuitSection, Layout.gatePosition] using Nat.add_le_add_left (Nat.mul_le_mul_left 4 h) layout.inputLength

theorem Layout.copyContains_disjoint {layout : Layout} {a b : Nat} (ordered : a < b) (bFits : b < layout.copies)
    (p : Rat) (belongs : layout.copyContains a p = true) : layout.copyContains b p = false := by
  apply Bool.eq_false_iff.mpr
  intro both
  simp only [Layout.copyContains, Bool.or_eq_true, List.any_eq_true] at belongs both
  have aFits := ordered.trans bFits
  rcases belongs with inCircuit | ⟨ra, ma, inputA⟩ <;> rcases both with inOtherCircuit | ⟨rb, mb, inputB⟩
  · exact CutSection.separated (layout.circuitSections_disjoint ordered) p inCircuit inOtherCircuit
  · exact CutSection.separated ((layout.inputSection_end bFits mb).trans (Nat.le_add_right ..)) p inputB inCircuit
  · exact CutSection.separated ((layout.inputSection_end aFits ma).trans (Nat.le_add_right ..)) p inputA inOtherCircuit
  · exact layout.inputSections_disjoint aFits bFits ordered.ne ma mb p inputA inputB

def Layout.reliableCopies (layout : Layout) (cuts : List Rational) : List Nat :=
  (List.range layout.copies).filter fun copy => (layout.scaleCuts cuts).countP (layout.copyContains copy) ≤ 2 * layout.gates

theorem Layout.reliableCopies_count {layout : Layout} {cuts : List Rational}
    (enough : ∀ copy < layout.copies, 2 * layout.gates ≤ (layout.scaleCuts cuts).countP (layout.circuitSection copy).contains)
    (budget : cuts.length ≤ layout.copies * (2 * layout.gates) + layout.dimensions) :
    2 * layout.dimensions ≤ (layout.reliableCopies cuts).length := by
  let copies := List.range layout.copies
  let predicates := copies.map layout.copyContains
  let counts := predicates.map fun p => (layout.scaleCuts cuts).countP p
  have disjoint : predicates.Pairwise (fun p q => ∀ cut, p cut = true → q cut = false) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range (n := layout.copies))
    intro a b _ member order
    exact layout.copyContains_disjoint order (List.mem_range.mp member)
  have total := sum_occupancies_le predicates (layout.scaleCuts cuts) disjoint
  have length : counts.length = layout.copies := by simp [counts, predicates, copies]
  have lower (count : Nat) (member : count ∈ counts) : 2 * layout.gates ≤ count := by
    obtain ⟨p, pm, rfl⟩ := List.mem_map.mp member
    obtain ⟨copy, cm, rfl⟩ := List.mem_map.mp pm
    apply (enough copy (List.mem_range.mp cm)).trans
    apply countP_le_of_imp
    intro point _ yes
    simp [Layout.copyContains, yes]
  have capped : counts.sum ≤ counts.length * (2 * layout.gates) + layout.dimensions := by
    rw [length]
    exact total.trans (by simpa [Layout.scaleCuts] using budget)
  have few := surplus_occupancy_count (2 * layout.gates) layout.dimensions counts lower capped
  have partition := counts.length_eq_countP_add_countP (fun count => count ≤ 2 * layout.gates)
  have good : counts.countP (fun count => count ≤ 2 * layout.gates) = (layout.reliableCopies cuts).length := by
    simp [counts, predicates, copies, Layout.reliableCopies, List.countP_eq_length_filter, List.filter_map, Function.comp_def]
  have bad : counts.countP (fun count => ¬ decide (count ≤ 2 * layout.gates) = true) =
      counts.countP (fun count => 2 * layout.gates < count) := by
    apply List.countP_congr
    intro n _
    simp only [decide_eq_true_eq, not_le]
  rw [length, good, bad, Layout.copies] at partition
  omega

theorem Layout.reliableCopy_exact {layout : Layout} {cuts : List Rational} {copy : Nat}
    (reliable : copy ∈ layout.reliableCopies cuts)
    (found : ∀ region ∈ layout.circuitSections copy, ∃ cut ∈ layout.scaleCuts cuts, region.contains cut = true) :
    (∀ region ∈ layout.inputSections copy, ∀ cut ∈ layout.scaleCuts cuts, region.contains cut = false) ∧
      (∀ region ∈ layout.circuitSections copy, (layout.scaleCuts cuts).countP region.contains = 1) ∧
      (∀ cut ∈ layout.scaleCuts cuts, (layout.circuitSection copy).contains cut = true →
        ∃ region ∈ layout.circuitSections copy, region.contains cut = true) := by
  let scaled := layout.scaleCuts cuts
  let circle := (layout.circuitSection copy).contains
  let gateRegions := layout.circuitSections copy
  let inGate (p : Rat) := gateRegions.any (fun area => area.contains p)
  let inputPart (p : Rat) := (layout.inputSections copy).any (fun area => area.contains p)
  obtain ⟨inCopies, budget⟩ := List.mem_filter.mp reliable
  have copyFits : copy < layout.copies := List.mem_range.mp inCopies
  have bound : scaled.countP (layout.copyContains copy) ≤ 2 * layout.gates := of_decide_eq_true budget
  have split : scaled.countP (layout.copyContains copy) = scaled.countP circle + scaled.countP inputPart := by
    apply countP_disjoint_or
    intro p _ cp
    apply Bool.eq_false_iff.mpr
    intro ip
    obtain ⟨area, mem, there⟩ := List.any_eq_true.mp ip
    exact CutSection.separated ((layout.inputSection_end copyFits mem).trans (Nat.le_add_right ..)) p there cp
  have atLeast : 2 * layout.gates ≤ scaled.countP circle := layout.circuit_mandatoryCuts found
  have noneInput : scaled.countP inputPart = 0 := by omega
  have atMost : scaled.countP circle ≤ 2 * layout.gates := by omega
  have gateCover (p : Rat) (_ : p ∈ scaled) (inside : inGate p = true) : circle p = true := by
    obtain ⟨area, mem, cutInside⟩ := List.any_eq_true.mp inside
    obtain ⟨lo, hi⟩ := layout.circuitSections_inside mem
    exact CutSection.contains_of_refines lo hi cutInside
  have unionEq : scaled.countP inGate = (gateRegions.map fun area => scaled.countP area.contains).sum := by
    simpa only [inGate, List.any_map, List.map_map, Function.comp_def] using
      countP_union (gateRegions.map CutSection.contains) scaled (layout.circuitPredicates_disjoint copy)
  have countPositive (area : CutSection) (mem : area ∈ gateRegions) : 1 ≤ scaled.countP area.contains :=
    Nat.succ_le_of_lt (List.countP_pos_iff.mpr (found area mem))
  have positive (n : Nat) (member : n ∈ gateRegions.map fun area => scaled.countP area.contains) : 1 ≤ n := by
    obtain ⟨area, mem, rfl⟩ := List.mem_map.mp member
    exact countPositive area mem
  have byLength : (gateRegions.map fun area => scaled.countP area.contains).sum ≤
      (gateRegions.map fun area => scaled.countP area.contains).length := by
    simpa only [List.length_map, gateRegions, layout.circuitSections_length, ← unionEq] using
      (countP_le_of_imp scaled gateCover).trans atMost
  have everyCount := all_one_of_sum_le_length _ positive byLength
  have allOne : ∀ area ∈ gateRegions, scaled.countP area.contains = 1 :=
    fun area mem => everyCount _ (List.mem_map_of_mem mem)
  have unionFull : scaled.countP inGate = 2 * layout.gates := by
    rw [unionEq]
    have ones : (gateRegions.map fun area => scaled.countP area.contains) = List.replicate gateRegions.length 1 :=
      List.eq_replicate_iff.mpr ⟨List.length_map _, fun n mem => everyCount n mem⟩
    rw [ones, List.sum_replicate, smul_eq_mul, mul_one, layout.circuitSections_length]
  have partition := countP_partition scaled gateCover
  have noneOther : scaled.countP (fun p => circle p && !inGate p) = 0 := by omega
  refine ⟨?_, allOne, ?_⟩
  · intro area member p pMem
    apply Bool.eq_false_iff.mpr
    intro inside
    exact (List.countP_eq_zero.mp noneInput p pMem) (List.any_eq_true.mpr ⟨area, member, inside⟩)
  · intro p pMem inside
    have inGateTrue : inGate p = true := by
      have denied := List.countP_eq_zero.mp noneOther p pMem
      by_contra absent
      exact denied (by simp [show circle p = true from inside, Bool.eq_false_iff.mpr absent])
    exact List.any_eq_true.mp inGateTrue

def Layout.prefixSections (layout : Layout) (copies : Nat) : List CutSection :=
  (0, layout.inputLength) :: (List.range copies).map layout.circuitSection

theorem Layout.prefixSections_disjoint (layout : Layout) (copies : Nat) :
    ((layout.prefixSections copies).map CutSection.contains).Pairwise (fun p q => ∀ x, p x = true → q x = false) := by
  have sectionsOrder : (layout.prefixSections copies).Pairwise (fun a b : CutSection => a.2 ≤ b.1) := by
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro area mem
      obtain ⟨copy, _, rfl⟩ := List.mem_map.mp mem
      exact Nat.le_add_right ..
    · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => layout.circuitSections_disjoint h))
  exact List.pairwise_map.mpr (sectionsOrder.imp (fun order p yes =>
    Bool.eq_false_iff.mpr fun second => CutSection.separated order p yes second))

theorem Layout.prefixSections_count (layout : Layout) (copies : Nat) (cuts : List Rational) :
    (layout.scaleCuts cuts).countP (fun p => (layout.prefixSections copies).any (·.contains p)) =
      (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) +
      ((List.range copies).map fun copy => (layout.scaleCuts cuts).countP (layout.circuitSection copy).contains).sum := by
  simpa only [List.any_cons, List.any_map, List.map_map, Function.comp_def, Layout.prefixSections, List.map_cons, List.sum_cons] using
    countP_union ((layout.prefixSections copies).map CutSection.contains) (layout.scaleCuts cuts)
      (layout.prefixSections_disjoint copies)

private theorem circuitCounts_lower {layout : Layout} {cuts : List Rational}
    (enough : ∀ copy < layout.copies, 2 * layout.gates ≤ (layout.scaleCuts cuts).countP (layout.circuitSection copy).contains)
    (copies : List Nat) (within : ∀ copy ∈ copies, copy < layout.copies) :
    copies.length * (2 * layout.gates) ≤
      (copies.map fun copy => (layout.scaleCuts cuts).countP (layout.circuitSection copy).contains).sum := by
  induction copies with
  | nil => simp
  | cons copy rest ih =>
    have current := enough copy (within copy List.mem_cons_self)
    have later := ih fun c mem => within c (List.mem_cons_of_mem _ mem)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rw [Nat.succ_mul rest.length (2 * layout.gates)]
    omega

theorem Layout.inputCutBudget {layout : Layout} {cuts : List Rational}
    (enough : ∀ copy < layout.copies, 2 * layout.gates ≤ (layout.scaleCuts cuts).countP (layout.circuitSection copy).contains)
    (budget : cuts.length ≤ layout.copies * (2 * layout.gates) + layout.dimensions) :
    (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) ≤ layout.dimensions := by
  have all := List.countP_le_length (l := layout.scaleCuts cuts)
    (p := fun p => (layout.prefixSections layout.copies).any (·.contains p))
  rw [layout.prefixSections_count, show (layout.scaleCuts cuts).length = cuts.length by simp [Layout.scaleCuts]] at all
  have assigned := circuitCounts_lower enough (List.range layout.copies) (fun _ mem => List.mem_range.mp mem)
  simp only [List.length_range] at assigned
  omega

theorem Layout.exhaustedCuts {layout : Layout} {cuts : List Rational}
    (enough : ∀ copy < layout.copies, 2 * layout.gates ≤ (layout.scaleCuts cuts).countP (layout.circuitSection copy).contains)
    (budget : cuts.length ≤ layout.copies * (2 * layout.gates) + layout.dimensions)
    (full : (layout.scaleCuts cuts).countP (CutSection.contains (0, layout.inputLength)) = layout.dimensions) :
    (∀ p ∈ layout.scaleCuts cuts, (layout.prefixSections layout.copies).any (·.contains p) = true) ∧
      (∀ copy < layout.copies, (layout.scaleCuts cuts).countP (layout.circuitSection copy).contains = 2 * layout.gates) := by
  let count (copy : Nat) := (layout.scaleCuts cuts).countP (layout.circuitSection copy).contains
  let covered (p : Rat) := (layout.prefixSections layout.copies).any (·.contains p)
  have all := List.countP_le_length (l := layout.scaleCuts cuts) (p := covered)
  have countEq : (layout.scaleCuts cuts).countP covered =
      layout.dimensions + ((List.range layout.copies).map count).sum := by
    change (layout.scaleCuts cuts).countP (fun p => (layout.prefixSections layout.copies).any (·.contains p)) = _
    rw [layout.prefixSections_count, full]
  have assigned := circuitCounts_lower enough (List.range layout.copies) (fun _ mem => List.mem_range.mp mem)
  simp only [List.length_range] at assigned
  have hlen : (layout.scaleCuts cuts).length = cuts.length := by simp [Layout.scaleCuts]
  rw [hlen] at all
  have assigned' : layout.copies * (2 * layout.gates) ≤ ((List.range layout.copies).map count).sum := assigned
  have total : ((List.range layout.copies).map count).sum = layout.copies * (2 * layout.gates) := by omega
  refine ⟨List.countP_eq_length.mp (by omega : (layout.scaleCuts cuts).countP covered = (layout.scaleCuts cuts).length), ?_⟩
  intro copy fits
  have pointwise (copies : List Nat) (within : ∀ c ∈ copies, c < layout.copies)
      (sum : (copies.map count).sum = copies.length * (2 * layout.gates)) : ∀ c ∈ copies, count c = 2 * layout.gates := by
    induction copies with
    | nil => simp
    | cons first rest ih =>
      have firstMin := enough first (within first List.mem_cons_self)
      have restWithin (c : Nat) (mem : c ∈ rest) := within c (List.mem_cons_of_mem _ mem)
      have restMin := circuitCounts_lower enough rest restWithin
      change 2 * layout.gates ≤ count first at firstMin
      change rest.length * (2 * layout.gates) ≤ (rest.map count).sum at restMin
      simp only [List.map_cons, List.sum_cons, List.length_cons] at sum
      rw [Nat.succ_mul rest.length (2 * layout.gates)] at sum
      intro c mem
      rcases List.mem_cons.mp mem with rfl | later
      · omega
      · exact ih restWithin (by omega) c later
  exact pointwise (List.range layout.copies) (fun _ mem => List.mem_range.mp mem) (by simpa using total) copy (List.mem_range.mpr fits)

end TFNP.NDStrongTucker
