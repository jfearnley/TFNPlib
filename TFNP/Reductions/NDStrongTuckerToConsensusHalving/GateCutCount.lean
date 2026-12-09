import TFNP.Reductions.NDStrongTuckerToConsensusHalving.CutBudget
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.ForcedCuts

/-! # Counting the mandatory cuts in one circuit copy -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

abbrev CutSection := Nat × Nat

def CutSection.contains (region : CutSection) (cut : Rat) : Bool :=
  (region.1 : Rat) < cut && cut < (region.2 : Rat)

def Layout.circuitSection (layout : Layout) (copy : Nat) : CutSection :=
  (layout.gatePosition copy 0, layout.gatePosition copy layout.gates)

def Layout.gateSections (layout : Layout) (copy index : Nat) : List CutSection :=
  let start := layout.gatePosition copy index
  [(start, start + 3), (start + 3, start + 4)]

def Layout.circuitSections (layout : Layout) (copy : Nat) : List CutSection :=
  (List.range layout.gates).flatMap (layout.gateSections copy)

theorem gatePosition_step {layout : Layout} {copy i j : Nat} (order : i < j) :
    layout.gatePosition copy i + 4 ≤ layout.gatePosition copy j := by
  have step := Nat.mul_le_mul_left 4 (Nat.add_le_add_left (Nat.succ_le_of_lt order) (copy * layout.gates))
  unfold Layout.gatePosition
  simp only [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.mul_add, Nat.mul_one] at step
  omega

theorem gatePosition_mono (layout : Layout) (copy : Nat) {i j : Nat} (order : i ≤ j) :
    layout.gatePosition copy i ≤ layout.gatePosition copy j := by
  unfold Layout.gatePosition
  gcongr

theorem Layout.circuitSections_ordered (layout : Layout) (copy : Nat) :
    (layout.circuitSections copy).Pairwise (fun a b => a.2 ≤ b.1) := by
  have ranges : (List.range layout.gates).Pairwise (· < ·) := List.pairwise_lt_range
  rw [Layout.circuitSections, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro index _
    simp [Layout.gateSections]
  · apply ranges.imp
    intro i j order a hA b hB
    have skip := gatePosition_step (layout := layout) (copy := copy) order
    simp only [Layout.gateSections, List.mem_cons, List.not_mem_nil, or_false] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> dsimp <;> omega

theorem Layout.circuitSections_length (layout : Layout) (copy : Nat) :
    (layout.circuitSections copy).length = 2 * layout.gates := by
  simp [Layout.circuitSections, Layout.gateSections, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

theorem Layout.circuitSections_inside {layout : Layout} {copy : Nat} {region : CutSection}
    (member : region ∈ layout.circuitSections copy) :
    (layout.circuitSection copy).1 ≤ region.1 ∧ region.2 ≤ (layout.circuitSection copy).2 := by
  obtain ⟨index, inside, choice⟩ := List.mem_flatMap.mp member
  have lo := gatePosition_mono layout copy (Nat.zero_le index)
  have hi := gatePosition_step (layout := layout) (copy := copy) (List.mem_range.mp inside)
  simp only [Layout.gateSections, List.mem_cons, List.not_mem_nil, or_false] at choice
  rcases choice with rfl | rfl <;> simp only [Layout.circuitSection] <;> omega

theorem CutSection.contains_of_refines {outer inner : CutSection} {p : Rat}
    (low : outer.1 ≤ inner.1) (high : inner.2 ≤ outer.2) (member : inner.contains p = true) :
    outer.contains p = true := by
  simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at member ⊢
  exact ⟨(show (outer.1 : Rat) ≤ inner.1 by exact_mod_cast low).trans_lt member.1,
    member.2.trans_le (show (inner.2 : Rat) ≤ outer.2 by exact_mod_cast high)⟩

theorem Layout.circuitPredicates_disjoint (layout : Layout) (copy : Nat) :
    ((layout.circuitSections copy).map CutSection.contains).Pairwise (fun p q => ∀ x, p x = true → q x = false) := by
  apply List.pairwise_map.mpr
  apply (layout.circuitSections_ordered copy).imp
  intro a b before point ha
  simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq] at ha
  have order : (a.2 : Rat) ≤ b.1 := by exact_mod_cast before
  have below : ¬ (b.1 : Rat) < point := not_lt_of_ge (ha.2.trans_le order).le
  simp [CutSection.contains, below]

theorem Layout.circuit_mandatoryCuts {layout : Layout} {copy : Nat} {cuts : List Rat}
    (found : ∀ region ∈ layout.circuitSections copy, ∃ cut ∈ cuts, region.contains cut = true) :
    2 * layout.gates ≤ cuts.countP (layout.circuitSection copy).contains := by
  let sections := layout.circuitSections copy
  let present := cuts.filter (layout.circuitSection copy).contains
  have all := sum_occupancies_le (sections.map CutSection.contains) present (layout.circuitPredicates_disjoint copy)
  have each (region : CutSection) (member : region ∈ sections) : 1 ≤ present.countP region.contains := by
    obtain ⟨cut, seen, there⟩ := found region member
    obtain ⟨low, high⟩ := layout.circuitSections_inside member
    have cutMem : cut ∈ present := List.mem_filter.mpr ⟨seen, CutSection.contains_of_refines low high there⟩
    exact Nat.succ_le_of_lt (List.countP_pos_iff.mpr ⟨cut, cutMem, there⟩)
  have lower (xs : List CutSection) (holds : ∀ region ∈ xs, 1 ≤ present.countP region.contains) :
      xs.length ≤ (xs.map fun region => present.countP region.contains).sum := by
    induction xs with
    | nil => simp
    | cons region rest ih =>
      have head := holds region List.mem_cons_self
      have tail := ih (fun s hs => holds s (List.mem_cons_of_mem _ hs))
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have total := (lower sections each).trans (by simpa only [List.map_map, Function.comp_def] using all)
  simpa only [sections, present, layout.circuitSections_length, List.countP_eq_length_filter] using total

theorem circuitSections_have_cut {dimensions : Nat} {gates : List SimulatedGate} {outputs : List Nat}
    {epsilon : Rational} {cuts : List Rational} (copy : Nat) (copyFits : copy < 3 * dimensions)
    (ready : ∀ gate index, (gate, index) ∈ gates.zipIdx → gate.Fits ⟨dimensions, gates.length⟩ index)
    (epsilonPos : 0 < epsilon.denominator) (small : epsilon.toRat < 1 / 5)
    (ordered : orderedCuts Rational.zero cuts = true)
    (balance : ∀ agent ∈ constructionAgents dimensions gates outputs, balanced epsilon cuts agent = true) :
    let layout : Layout := ⟨dimensions, gates.length⟩
    ∀ region ∈ layout.circuitSections copy, ∃ cut ∈ layout.scaleCuts cuts, region.contains cut = true := by
  let layout : Layout := ⟨dimensions, gates.length⟩
  change ∀ region ∈ layout.circuitSections copy, ∃ cut ∈ layout.scaleCuts cuts, region.contains cut = true
  intro region member
  obtain ⟨index, inRange, choice⟩ := List.mem_flatMap.mp member
  have inside : index < gates.length := List.mem_range.mp inRange
  let gate := gates[index]
  have gateMem : (gate, index) ∈ gates.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inside)
  have agentMem (a : Agent) (included : a ∈ [layout.gateAgent copy index gate, layout.auxiliaryAgent copy index]) :
      a ∈ constructionAgents dimensions gates outputs := by
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨copy, List.mem_range.mpr copyFits, List.mem_flatMap.mpr ⟨(gate, index), gateMem, included⟩⟩
  simp only [Layout.gateSections, List.mem_cons, List.not_mem_nil, or_false] at choice
  rcases choice with rfl | rfl
  · have cut := layout.gate_forces_cut copyFits inside (ready gate index gateMem) epsilonPos small ordered
      (balance _ (agentMem _ List.mem_cons_self))
    obtain ⟨p, inCuts, lo, hi⟩ := cut
    exact ⟨p, inCuts, by simp [CutSection.contains, lo, hi]⟩
  · have cut := layout.auxiliary_forces_cut copyFits inside epsilonPos (by linarith) ordered
      (balance _ (agentMem _ (by simp)))
    obtain ⟨p, inCuts, lo, hi⟩ := cut
    exact ⟨p, inCuts, by simp [CutSection.contains, lo, hi]⟩

theorem circuit_mandatoryCuts_of_balanced {dimensions : Nat} {gates : List SimulatedGate} {outputs : List Nat}
    {epsilon : Rational} {cuts : List Rational} (copy : Nat) (copyFits : copy < 3 * dimensions)
    (ready : ∀ gate index, (gate, index) ∈ gates.zipIdx → gate.Fits ⟨dimensions, gates.length⟩ index)
    (epsilonPos : 0 < epsilon.denominator) (small : epsilon.toRat < 1 / 5)
    (ordered : orderedCuts Rational.zero cuts = true)
    (balance : ∀ agent ∈ constructionAgents dimensions gates outputs, balanced epsilon cuts agent = true) :
    let layout : Layout := ⟨dimensions, gates.length⟩
    2 * gates.length ≤ (layout.scaleCuts cuts).countP (layout.circuitSection copy).contains :=
  Layout.circuit_mandatoryCuts (circuitSections_have_cut copy copyFits ready epsilonPos small ordered balance)

end TFNP.NDStrongTucker
