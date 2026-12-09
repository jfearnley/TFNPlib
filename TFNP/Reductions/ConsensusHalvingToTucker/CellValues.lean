import Mathlib.Algebra.BigOperators.Intervals
import TFNP.Problems.ConsensusHalving.Semantics
import TFNP.Reductions.ConsensusHalvingToTucker.Color

/-! # Cellwise valuations on the Consensus Halving mesh

The finite sum is used for reasoning about adjacent Tucker vertices. The
valuation program continues to evaluate the intervals between consecutive cuts.
-/

namespace TFNP.ConsensusHalving

open Finset
open scoped BigOperators

def meshPoint (mesh index : Nat) : Rational := ⟨Int.ofNat index, mesh⟩

@[simp] theorem meshPoint_toRat (mesh index : Nat) :
    (meshPoint mesh index).toRat = (index : Rat) / mesh := by
  simp [meshPoint, Rational.toRat_eq_div]

def cellMass (agent : Agent) (mesh cell : Nat) : Rat :=
  (valueOn agent (meshPoint mesh cell) (meshPoint mesh (cell + 1))).toRat

private theorem meshPoint_mono (mesh : Nat) {a b : Nat} (hab : a ≤ b) :
    (meshPoint mesh a).toRat ≤ (meshPoint mesh b).toRat := by
  simp only [meshPoint_toRat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)

private theorem interval_eq_cell_sum (agent : Agent) (mesh : Nat) (positive : 0 < mesh)
    (valid : agent.all Block.valid = true) {a b : Nat} (ordered : a ≤ b) :
    (valueOn agent (meshPoint mesh a) (meshPoint mesh b)).toRat = ∑ k ∈ Ico a b, cellMass agent mesh k := by
  induction b, ordered using Nat.le_induction with
  | base => rw [valueOn_semantics agent valid positive positive le_rfl, sub_self, Ico_self, sum_empty]
  | succ b ordered ih =>
    rw [sum_Ico_succ_top ordered, ← ih, cellMass]
    exact (valueOn_additive agent valid positive positive positive
      (meshPoint_mono mesh ordered) (meshPoint_mono mesh (Nat.le_succ b))).symm

private def applySign (positive : Bool) (mass : Rat) : Rat := if positive then mass else -mass

private theorem applySign_sum (positive : Bool) (cells : Finset Nat) (mass : Nat → Rat) :
    applySign positive (∑ cell ∈ cells, mass cell) = ∑ cell ∈ cells, applySign positive (mass cell) := by
  cases positive <;> simp [applySign, sum_neg_distrib]

private theorem signAt_cons_before (positive : Bool) (cut cell : Nat) (rest : List Nat)
    (before : cell < cut) (sorted : ∀ p ∈ rest, cut < p) :
    PrefixPartition.signAt ⟨positive, cut :: rest⟩ cell = positive := by
  have empty : (cut :: rest).filter (fun k => decide (k ≤ cell)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    obtain rfl | present := List.mem_cons.mp hk
    · simp [Nat.not_le.mpr before]
    · simp [Nat.not_le.mpr (before.trans (sorted k present))]
  simp [PrefixPartition.signAt, empty, flipByParity]

private theorem signAt_cons_after (positive : Bool) (cut cell : Nat) (rest : List Nat)
    (after : cut ≤ cell) :
    PrefixPartition.signAt ⟨positive, cut :: rest⟩ cell = PrefixPartition.signAt ⟨!positive, rest⟩ cell := by
  simp only [PrefixPartition.signAt, List.filter_cons, decide_eq_true_eq, ite_eq_left after, List.length_cons]
  unfold flipByParity
  split <;> split <;> simp_all <;> omega

private theorem alternatingValue_grid (agent : Agent) (mesh : Nat) (meshPos : 0 < mesh)
    (valid : agent.all Block.valid = true) (cuts : List Nat) (sorted : cuts.Pairwise (· < ·))
    (left : Nat) (leftInside : left ≤ mesh) (interior : ∀ p ∈ cuts, left ≤ p ∧ p < mesh) (positive : Bool) :
    alternatingValue agent (meshPoint mesh left) positive (cuts.map (meshPoint mesh) ++ [meshPoint mesh mesh]) =
      ∑ cell ∈ Ico left mesh, applySign (PrefixPartition.signAt ⟨positive, cuts⟩ cell) (cellMass agent mesh cell) := by
  induction cuts generalizing left positive with
  | nil =>
    change applySign positive (valueOn agent (meshPoint mesh left) (meshPoint mesh mesh)).toRat + 0 = _
    rw [add_zero, interval_eq_cell_sum agent mesh meshPos valid leftInside, applySign_sum]
    simp [PrefixPartition.signAt, flipByParity]
  | cons cut rest ih =>
    have cutBounds := interior cut (by simp)
    obtain ⟨ordered, restSorted⟩ := List.pairwise_cons.mp sorted
    have restBounds : ∀ p ∈ rest, cut ≤ p ∧ p < mesh := fun p hp =>
      ⟨(ordered p hp).le, (interior p (List.mem_cons_of_mem _ hp)).2⟩
    change applySign positive (valueOn agent (meshPoint mesh left) (meshPoint mesh cut)).toRat +
      alternatingValue agent (meshPoint mesh cut) (!positive) (rest.map (meshPoint mesh) ++ [meshPoint mesh mesh]) = _
    rw [interval_eq_cell_sum agent mesh meshPos valid cutBounds.1, applySign_sum,
      ih restSorted cut cutBounds.2.le restBounds (!positive),
      ← sum_Ico_consecutive _ cutBounds.1 cutBounds.2.le]
    congr 1
    · apply sum_congr rfl
      intro cell inRange
      rw [signAt_cons_before positive cut cell rest (mem_Ico.mp inRange).2 ordered]
    · apply sum_congr rfl
      intro cell inRange
      rw [signAt_cons_after positive cut cell rest (mem_Ico.mp inRange).1]

theorem signedDifference_cells (agent : Agent) (mesh : Nat) (meshPos : 0 < mesh)
    (valid : agent.all Block.valid = true) (partition : PrefixPartition)
    (sorted : partition.cuts.Pairwise (· < ·)) (interior : ∀ p ∈ partition.cuts, p < mesh) :
    (signedDifference agent partition.firstSign (partition.cuts.map (meshPoint mesh))).toRat =
      ∑ cell ∈ Ico 0 mesh, applySign (partition.signAt cell) (cellMass agent mesh cell) := by
  have bridge (a b : Rational) (same : a.toRat = b.toRat) (ha : 0 < a.denominator) (hb : 0 < b.denominator) :
      ∀ (left : Rational) (hl : 0 < left.denominator) (ordered : left.toRat ≤ a.toRat),
        (valueOn agent left a).toRat = (valueOn agent left b).toRat := by
    intro left hl ordered
    rw [valueOn_semantics agent valid hl ha ordered, valueOn_semantics agent valid hl hb (same ▸ ordered), same]
  have zeroEq : (meshPoint mesh 0).toRat = Rational.zero.toRat := by simp
  have oneEq : (meshPoint mesh mesh).toRat = Rational.one.toRat := by simp [meshPos.ne']
  have gridBridge (cuts : List Nat) (left : Nat) (hle : left ≤ mesh)
      (sorted : cuts.Pairwise (· < ·)) (inside : ∀ p ∈ cuts, left ≤ p ∧ p < mesh) (positive : Bool) :
      alternatingValue agent (meshPoint mesh left) positive (cuts.map (meshPoint mesh) ++ [Rational.one]) =
        alternatingValue agent (meshPoint mesh left) positive (cuts.map (meshPoint mesh) ++ [meshPoint mesh mesh]) := by
    induction cuts generalizing left positive with
    | nil =>
      simp only [List.map_nil, List.nil_append, alternatingValue]
      rw [bridge (meshPoint mesh mesh) Rational.one oneEq meshPos Nat.one_pos _ meshPos (meshPoint_mono mesh hle)]
    | cons cut rest ih =>
      obtain ⟨order, tail⟩ := List.pairwise_cons.mp sorted
      simp only [List.map_cons, List.cons_append, alternatingValue]
      rw [ih cut (inside cut (by simp)).2.le tail
        (fun p hp => ⟨(order p hp).le, (inside p (List.mem_cons_of_mem _ hp)).2⟩) (!positive)]
  have leftBridge :
      alternatingValue agent Rational.zero partition.firstSign (partition.cuts.map (meshPoint mesh) ++ [Rational.one]) =
        alternatingValue agent (meshPoint mesh 0) partition.firstSign (partition.cuts.map (meshPoint mesh) ++ [Rational.one]) := by
    have first (right : Rational) (hr : 0 < right.denominator) (nonnegative : 0 ≤ right.toRat) :
        (valueOn agent Rational.zero right).toRat = (valueOn agent (meshPoint mesh 0) right).toRat := by
      have ordered : (meshPoint mesh 0).toRat ≤ right.toRat := by simpa [zeroEq] using nonnegative
      rw [valueOn_semantics agent valid Nat.one_pos hr (by simpa using nonnegative),
        valueOn_semantics agent valid meshPos hr ordered, zeroEq]
    cases partition.cuts with
    | nil => simp [alternatingValue, first Rational.one Nat.one_pos (by simp)]
    | cons cut rest =>
      simp [alternatingValue, first (meshPoint mesh cut) meshPos (by simp; positivity)]
  have den : ∀ point ∈ partition.cuts.map (meshPoint mesh), 0 < point.denominator := by
    intro point h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact meshPos
  have sem := (difference_semantics agent _ valid den).2
  have signed : (signedDifference agent partition.firstSign (partition.cuts.map (meshPoint mesh))).toRat =
      alternatingValue agent Rational.zero partition.firstSign (partition.cuts.map (meshPoint mesh) ++ [Rational.one]) := by
    by_cases sign : partition.firstSign = true
    · simpa [signedDifference, sign] using sem
    · have neg := alternatingValue_negate agent Rational.zero true (partition.cuts.map (meshPoint mesh) ++ [Rational.one])
      have signFalse := Bool.eq_false_iff.mpr sign
      simp only [signedDifference, signFalse, Bool.false_eq_true, ↓reduceIte, Rational.negate_toRat, sem]
      exact neg.symm
  rw [signed, leftBridge, gridBridge partition.cuts 0 (Nat.zero_le _) sorted
    (fun p hp => ⟨Nat.zero_le _, interior p hp⟩) partition.firstSign]
  exact alternatingValue_grid agent mesh meshPos valid partition.cuts sorted 0 (Nat.zero_le _)
    (fun p hp => ⟨Nat.zero_le _, interior p hp⟩) partition.firstSign

private theorem agent_density_bound (x : Instance) (agent : Agent) (present : agent ∈ x.agents) :
    (agent.map fun b => b.density.numerator.natAbs).sum ≤ densityBound x := by
  let weight (a : Agent) := (a.map fun b => b.density.numerator.natAbs).sum
  have blocks (a : Agent) (start : Nat) :
      a.foldl (fun acc b => acc + b.density.numerator.natAbs) start = start + weight a := by
    induction a generalizing start with
    | nil => simp [weight]
    | cons b rest ih => simp [weight, ih, Nat.add_assoc]
  have all (agents : List Agent) (start : Nat) :
      agents.foldl (fun total a => a.foldl (fun acc b => acc + b.density.numerator.natAbs) total) start =
        start + (agents.map weight).sum := by
    induction agents generalizing start with
    | nil => simp
    | cons a rest ih => rw [List.foldl_cons, ih, blocks]; simp [Nat.add_assoc]
  rw [densityBound, all, Nat.zero_add]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨agent, present, rfl⟩ : weight agent ∈ x.agents.map weight)

theorem cellMass_range (x : Instance) (agent : Agent) (present : agent ∈ x.agents)
    (valid : agent.all Block.valid = true) (cell : Nat) :
    0 ≤ cellMass agent (mesh x) cell ∧ cellMass agent (mesh x) cell ≤ (densityBound x : Rat) / mesh x := by
  have meshPos : 0 < mesh x := by simp [mesh]
  have bound := valueOn_range agent valid meshPos meshPos (meshPoint_mono (mesh x) (Nat.le_succ cell))
  refine ⟨bound.1, bound.2.trans ?_⟩
  simp only [meshPoint_toRat, Nat.cast_succ, ← sub_div, add_sub_cancel_left, one_div]
  rw [mul_comm, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have castBound : (((agent.map fun b => b.density.numerator.natAbs).sum : Nat) : Rat) ≤
      (densityBound x : Rat) := by exact_mod_cast agent_density_bound x agent present
  rwa [Nat.cast_list_sum, List.map_map] at castBound

theorem paired_commands_imbalance (x : Instance) (agent : Agent) (present : agent ∈ x.agents)
    (valid : agent.all Block.valid = true) (pairs : List (Int × Int))
    (close : ∀ p ∈ pairs, p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1) :
    let left := prefixPartition (mesh x, pairs.map Prod.fst)
    let right := prefixPartition (mesh x, pairs.map Prod.snd)
    |(signedDifference agent left.firstSign (left.cuts.map (meshPoint (mesh x)))).toRat -
      (signedDifference agent right.firstSign (right.cuts.map (meshPoint (mesh x)))).toRat| ≤
      (pairs.length : Rat) * (2 * ((densityBound x : Rat) / mesh x)) := by
  let m := mesh x
  have meshPos : 0 < m := by simp [m, mesh]
  let left := prefixPartition (m, pairs.map Prod.fst)
  let right := prefixPartition (m, pairs.map Prod.snd)
  let mass := cellMass agent m
  let delta (cell : Nat) := applySign (left.signAt cell) (mass cell) - applySign (right.signAt cell) (mass cell)
  let affected := (pairs.map fun p => min p.1.natAbs p.2.natAbs).toFinset
  let active := (Ico 0 m).filter (· ∈ affected)
  have count : active.card ≤ pairs.length := by
    apply (card_le_card (show active ⊆ affected from fun cell h => (mem_filter.mp h).2)).trans
    simpa [affected] using (List.toFinset_card_le (l := pairs.map fun p => min p.1.natAbs p.2.natAbs))
  change |(signedDifference agent left.firstSign (left.cuts.map (meshPoint m))).toRat -
    (signedDifference agent right.firstSign (right.cuts.map (meshPoint m))).toRat| ≤ _
  have value (commands : List Int) :
      let part := prefixPartition (m, commands)
      (signedDifference agent part.firstSign (part.cuts.map (meshPoint m))).toRat =
        ∑ cell ∈ Ico 0 m, applySign (part.signAt cell) (mass cell) :=
    signedDifference_cells agent m meshPos valid _ (prefixPartition_ordered m commands)
      (fun p hp => (prefixPartition_inside m commands p hp).2)
  rw [value (pairs.map Prod.fst), value (pairs.map Prod.snd), ← sum_sub_distrib]
  change |∑ c ∈ Ico 0 m, delta c| ≤ _
  have unaffected (cell : Nat) (inRange : cell ∈ Ico 0 m) (away : cell ∉ affected) : delta cell = 0 := by
    have same := PrefixPartition.paired_commands_agree m cell (mem_Ico.mp inRange).2 pairs
      ⟨true, []⟩ ⟨true, []⟩ rfl close (fun p hp equal => away (by
        apply List.mem_toFinset.mpr
        exact List.mem_map.mpr ⟨p, hp, equal.symm⟩))
    change left.signAt cell = right.signAt cell at same
    simp [delta, same]
  have sum_eq : (∑ cell ∈ Ico 0 m, delta cell) = ∑ cell ∈ active, delta cell := by
    rw [show active = (Ico 0 m).filter (· ∈ affected) from rfl, sum_filter]
    apply sum_congr rfl
    intro cell hc
    by_cases h : cell ∈ affected
    · simp [h]
    · rw [ite_eq_right h]
      exact unaffected cell hc h
  rw [sum_eq]
  have perCell (cell : Nat) : |delta cell| ≤ 2 * ((densityBound x : Rat) / m) := by
    have bounds := cellMass_range x agent present valid cell
    change 0 ≤ mass cell ∧ mass cell ≤ (densityBound x : Rat) / m at bounds
    have cap : 0 ≤ (densityBound x : Rat) / m := bounds.1.trans bounds.2
    unfold delta applySign
    split <;> split <;> apply abs_le.mpr <;> constructor <;> linarith [bounds.1, bounds.2]
  calc
    _ ≤ ∑ cell ∈ active, |delta cell| := abs_sum_le_sum_abs delta active
    _ ≤ active.card • (2 * ((densityBound x : Rat) / m)) := sum_le_card_nsmul _ _ _ fun cell _ => perCell cell
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

theorem mesh_imbalance_le_tolerance (x : Instance) (valid : x.valid = true) (count : Nat)
    (fits : count ≤ x.agents.length) :
    (count : Rat) * (2 * ((densityBound x : Rat) / mesh x)) ≤ x.epsilon.toRat := by
  have meshPos : (0 : Rat) < mesh x := by exact_mod_cast (show 0 < mesh x by simp [mesh])
  simp only [Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨denominator, numerator⟩, _⟩ := valid
  have denPos : (0 : Rat) < x.epsilon.denominator := by exact_mod_cast denominator
  have numOne : (1 : Rat) ≤ x.epsilon.numerator := by exact_mod_cast (show 1 ≤ x.epsilon.numerator by omega)
  have meshBound : (count : Rat) * 2 * (densityBound x : Rat) * x.epsilon.denominator ≤ mesh x := by
    have base := Nat.mul_le_mul_right (densityBound x * x.epsilon.denominator) (Nat.mul_le_mul_left 2 fits)
    have expanded : count * 2 * densityBound x * x.epsilon.denominator ≤ mesh x := by
      unfold mesh
      calc
        _ = (2 * count) * (densityBound x * x.epsilon.denominator) := by ring
        _ ≤ (2 * x.agents.length) * (densityBound x * x.epsilon.denominator) := base
        _ ≤ _ := by rw [← mul_assoc]; omega
    exact_mod_cast expanded
  rw [← mul_div_assoc, ← mul_div_assoc, Rational.toRat_eq_div, div_le_div_iff₀ meshPos denPos]
  calc
    _ = (count : Rat) * 2 * (densityBound x : Rat) * x.epsilon.denominator := by ring
    _ ≤ (1 : Rat) * mesh x := by rw [one_mul]; exact meshBound
    _ ≤ _ := mul_le_mul_of_nonneg_right numOne meshPos.le

theorem prefixPartition_antipodal (agent : Agent) (valid : agent.all Block.valid = true)
    (mesh : Nat) (meshPos : 0 < mesh) (commands : List Int) (boundary : ∃ c ∈ commands, mesh ≤ c.natAbs) :
    let left := prefixPartition (mesh, commands)
    let right := prefixPartition (mesh, commands.map Neg.neg)
    right.firstSign = !left.firstSign ∧
      (signedDifference agent right.firstSign (right.cuts.map (meshPoint mesh))).toRat =
        -(signedDifference agent left.firstSign (left.cuts.map (meshPoint mesh))).toRat := by
  let left := prefixPartition (mesh, commands)
  let right := prefixPartition (mesh, commands.map Neg.neg)
  have opposite (cell : Nat) (inside : cell < mesh) : right.signAt cell = !left.signAt cell :=
    prefixPartition_negate_on_boundary mesh cell commands inside boundary
  have firstSign (cmds : List Int) : (prefixPartition (mesh, cmds)).signAt 0 = (prefixPartition (mesh, cmds)).firstSign := by
    have noCuts : (prefixPartition (mesh, cmds)).cuts.filter (fun k => decide (k ≤ 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro k hk
      simp [Nat.not_le.mpr (prefixPartition_inside mesh cmds k hk).1]
    simp only [PrefixPartition.signAt, noCuts, List.length_nil, flipByParity, Nat.zero_mod, beq_self_eq_true, ↓reduceIte]
  refine ⟨by simpa only [left, right, firstSign] using opposite 0 meshPos, ?_⟩
  have value (cmds : List Int) :
      let partition := prefixPartition (mesh, cmds)
      (signedDifference agent partition.firstSign (partition.cuts.map (meshPoint mesh))).toRat =
        ∑ cell ∈ Ico 0 mesh, applySign (partition.signAt cell) (cellMass agent mesh cell) :=
    signedDifference_cells agent mesh meshPos valid _ (prefixPartition_ordered mesh cmds)
      (fun p hp => (prefixPartition_inside mesh cmds p hp).2)
  change (signedDifference agent right.firstSign (right.cuts.map (meshPoint mesh))).toRat =
    -(signedDifference agent left.firstSign (left.cuts.map (meshPoint mesh))).toRat
  rw [value (commands.map Neg.neg), value commands, ← sum_neg_distrib]
  apply sum_congr rfl
  intro cell inRange
  change applySign (right.signAt cell) _ = -applySign (left.signAt cell) _
  rw [opposite cell (mem_Ico.mp inRange).2]
  cases left.signAt cell <;> simp [applySign]

end TFNP.ConsensusHalving
