import TFNP.Problems.ConsensusHalving
import Mathlib.Algebra.Order.Field.Basic

/-! # Rational interval values for step densities -/

namespace TFNP.ConsensusHalving

def Block.primitive (b : Block) (q : Rat) : Rat :=
  max 0 (min q b.right.toRat - b.left.toRat) * b.density.toRat

private theorem clipped_length {a b left right : Rat} (ordered : a ≤ b) (block : left ≤ right) :
    max 0 (min b right - left) - max 0 (min a right - left) = max 0 (min b right - max a left) := by
  by_cases before : a ≤ left
  · rw [max_eq_right before, min_eq_left (before.trans block), max_eq_left (sub_nonpos.mpr before), sub_zero]
  · have above : left ≤ a := le_of_not_ge before
    rw [max_eq_left above]
    by_cases inBlock : a ≤ right
    · have high : a ≤ min b right := le_min ordered inBlock
      rw [min_eq_left inBlock, max_eq_right (sub_nonneg.mpr (above.trans high)),
        max_eq_right (sub_nonneg.mpr above), max_eq_right (sub_nonneg.mpr high)]
      ring
    · have past : right ≤ a := le_of_not_ge inBlock
      rw [min_eq_right past, min_eq_right (past.trans ordered), sub_self, max_eq_left (sub_nonpos.mpr past)]

theorem Block.denominators {b : Block} (valid : b.valid = true) :
    0 < b.left.denominator ∧ 0 < b.right.denominator ∧ 0 < b.density.denominator := by
  simp only [Block.valid, inInterval, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact ⟨valid.1.1.1.1.1.1, valid.1.1.1.2.1.1, valid.1.2⟩

theorem Block.valueOn_toRat (b : Block) {a z : Rational} (valid : b.valid = true)
    (ha : 0 < a.denominator) (hz : 0 < z.denominator) (ordered : a.toRat ≤ z.toRat) :
    (b.valueOn a z).toRat = b.primitive z.toRat - b.primitive a.toRat := by
  obtain ⟨leftPos, rightPos, densityPos⟩ := b.denominators valid
  have blockOrder : b.left.toRat ≤ b.right.toRat := by
    apply (Rational.le_iff_of_pos leftPos rightPos).mp
    simp only [Block.valid, Bool.and_eq_true] at valid
    exact valid.1.1.2
  let lo := if a.le b.left then b.left else a
  let hi := if b.right.le z then b.right else z
  have loPos : 0 < lo.denominator := by
    unfold lo
    split <;> assumption
  have hiPos : 0 < hi.denominator := by
    unfold hi
    split <;> assumption
  have low : lo.toRat = max a.toRat b.left.toRat := by
    unfold lo
    by_cases le : a.le b.left = true
    · simpa [le] using (max_eq_right ((Rational.le_iff_of_pos ha leftPos).mp le)).symm
    · have greater := le_of_not_ge (fun test => le ((Rational.le_iff_of_pos ha leftPos).mpr test))
      simpa [le] using (max_eq_left greater).symm
  have high : hi.toRat = min z.toRat b.right.toRat := by
    unfold hi
    by_cases le : b.right.le z = true
    · have bound := (Rational.le_iff_of_pos rightPos hz).mp le
      simpa [le] using (min_eq_right bound).symm
    · have less := le_of_not_ge (fun test => le ((Rational.le_iff_of_pos rightPos hz).mpr test))
      simpa [le] using (min_eq_left less).symm
  have interval : (b.valueOn a z).toRat = max 0 (hi.toRat - lo.toRat) * b.density.toRat := by
    change (if lo.le hi then (hi.subRaw lo).mulRaw b.density else Rational.zero).toRat = _
    by_cases le : lo.le hi = true
    · have nonnegative := sub_nonneg.mpr ((Rational.le_iff_of_pos loPos hiPos).mp le)
      simp [le, Rational.subRaw_toRat hiPos loPos, max_eq_right nonnegative]
    · have negative := sub_nonpos.mpr (le_of_not_ge (fun h => le ((Rational.le_iff_of_pos loPos hiPos).mpr h)))
      simp [le, max_eq_left negative]
  rw [interval, low, high, Block.primitive, Block.primitive, ← sub_mul]
  rw [clipped_length ordered blockOrder]

theorem Block.valueOn_pos (b : Block) {a z : Rational} (valid : b.valid = true)
    (ha : 0 < a.denominator) (hz : 0 < z.denominator) : 0 < (b.valueOn a z).denominator := by
  obtain ⟨leftPos, rightPos, densityPos⟩ := b.denominators valid
  let lo := if a.le b.left then b.left else a
  let hi := if b.right.le z then b.right else z
  have loPos : 0 < lo.denominator := by unfold lo; split <;> assumption
  have hiPos : 0 < hi.denominator := by unfold hi; split <;> assumption
  change 0 < (if lo.le hi then (hi.subRaw lo).mulRaw b.density else Rational.zero).denominator
  split
  · exact Rational.mulRaw_pos (Rational.subRaw_pos hiPos loPos) densityPos
  · exact Nat.one_pos

theorem Block.valueOn_range (b : Block) {a z : Rational} (valid : b.valid = true)
    (ha : 0 < a.denominator) (hz : 0 < z.denominator) (ordered : a.toRat ≤ z.toRat) :
    0 ≤ (b.valueOn a z).toRat ∧
      (b.valueOn a z).toRat ≤ (z.toRat - a.toRat) * (b.density.numerator.natAbs : Rat) := by
  have densityPos : 0 < b.density.denominator := (b.denominators valid).2.2
  have densityNonneg : 0 ≤ b.density.numerator := by
    simp only [Block.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.2
  have densityRat : 0 ≤ b.density.toRat := by
    rw [Rational.toRat_eq_div]
    exact div_nonneg (by exact_mod_cast densityNonneg) (by positivity)
  have atMost : b.density.toRat ≤ (b.density.numerator.natAbs : Rat) := by
    have denOne : (1 : Rat) ≤ (b.density.denominator : Rat) := by exact_mod_cast densityPos
    have same : (b.density.numerator.natAbs : Rat) = (b.density.numerator : Rat) := by
      simpa only [Int.cast_natCast] using congrArg (fun n : Int => (n : Rat))
        (Int.natAbs_of_nonneg densityNonneg)
    rw [Rational.toRat_eq_div, same]
    rw [div_le_iff₀ (by positivity), ← mul_one (b.density.numerator : Rat)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left denOne (by exact_mod_cast densityNonneg)
  have blockOrder : b.left.toRat ≤ b.right.toRat := by
    obtain ⟨leftPos, rightPos, _⟩ := b.denominators valid
    apply (Rational.le_iff_of_pos leftPos rightPos).mp
    simp only [Block.valid, Bool.and_eq_true] at valid
    exact valid.1.1.2
  rw [b.valueOn_toRat valid ha hz ordered, Block.primitive, Block.primitive, ← sub_mul,
    clipped_length ordered blockOrder]
  refine ⟨mul_nonneg (le_max_left _ _) densityRat, ?_⟩
  refine mul_le_mul ?_ atMost densityRat (sub_nonneg.mpr ordered)
  exact max_le (sub_nonneg.mpr ordered) (sub_le_sub (min_le_left _ _) (le_max_left _ _))

def agentPrimitive (agent : Agent) (q : Rat) : Rat := (agent.map fun b => b.primitive q).sum

theorem valueOn_semantics (agent : Agent) {a z : Rational} (valid : agent.all Block.valid = true)
    (ha : 0 < a.denominator) (hz : 0 < z.denominator) (ordered : a.toRat ≤ z.toRat) :
    (valueOn agent a z).toRat = agentPrimitive agent z.toRat - agentPrimitive agent a.toRat := by
  have fold (blocks : Agent) (start : Rational) (startPos : 0 < start.denominator)
      (good : blocks.all Block.valid = true) :
      (blocks.foldl (fun total b => total.addRaw (b.valueOn a z)) start).toRat =
        start.toRat + (agentPrimitive blocks z.toRat - agentPrimitive blocks a.toRat) := by
    induction blocks generalizing start with
    | nil => simp [agentPrimitive]
    | cons block rest ih =>
      obtain ⟨blockOK, restOK⟩ := Bool.and_eq_true_iff.mp good
      have massPos := block.valueOn_pos blockOK ha hz
      simp only [List.foldl_cons]
      rw [ih _ (Rational.addRaw_pos startPos massPos) restOK,
        Rational.addRaw_toRat startPos massPos, block.valueOn_toRat blockOK ha hz ordered]
      simp only [agentPrimitive, List.map_cons, List.sum_cons]
      ring
  simpa only [valueOn, Rational.toRat_zero, zero_add] using fold agent Rational.zero Nat.one_pos valid

theorem valueOn_additive (agent : Agent) {a b c : Rational} (valid : agent.all Block.valid = true)
    (ha : 0 < a.denominator) (hb : 0 < b.denominator) (hc : 0 < c.denominator)
    (ab : a.toRat ≤ b.toRat) (bc : b.toRat ≤ c.toRat) :
    (valueOn agent a b).toRat + (valueOn agent b c).toRat = (valueOn agent a c).toRat := by
  rw [valueOn_semantics agent valid ha hb ab, valueOn_semantics agent valid hb hc bc,
    valueOn_semantics agent valid ha hc (ab.trans bc)]
  ring

theorem valueOn_pos (agent : Agent) {a z : Rational} (valid : agent.all Block.valid = true)
    (ha : 0 < a.denominator) (hz : 0 < z.denominator) : 0 < (valueOn agent a z).denominator := by
  have fold (blocks : Agent) (start : Rational) (hs : 0 < start.denominator)
      (good : blocks.all Block.valid = true) :
      0 < (blocks.foldl (fun total b => total.addRaw (b.valueOn a z)) start).denominator := by
    induction blocks generalizing start with
    | nil => exact hs
    | cons block rest ih =>
      obtain ⟨blockOK, restOK⟩ := Bool.and_eq_true_iff.mp good
      exact ih _ (Rational.addRaw_pos hs (block.valueOn_pos blockOK ha hz)) restOK
  exact fold agent Rational.zero Nat.one_pos valid

theorem valueOn_range (agent : Agent) {a z : Rational} (valid : agent.all Block.valid = true)
    (ha : 0 < a.denominator) (hz : 0 < z.denominator) (ordered : a.toRat ≤ z.toRat) :
    0 ≤ (valueOn agent a z).toRat ∧ (valueOn agent a z).toRat ≤
      (z.toRat - a.toRat) * ((agent.map fun b => b.density.numerator.natAbs).sum : Rat) := by
  rw [valueOn_semantics agent valid ha hz ordered]
  induction agent with
  | nil => simp [agentPrimitive]
  | cons b rest ih =>
    obtain ⟨bValid, restValid⟩ := Bool.and_eq_true_iff.mp valid
    have head := b.valueOn_range bValid ha hz ordered
    rw [b.valueOn_toRat bValid ha hz ordered] at head
    have tail := ih restValid
    simp only [agentPrimitive, List.map_cons, List.sum_cons, mul_add] at tail ⊢
    exact ⟨by linarith [head.1, tail.1], by linarith [head.2, tail.2]⟩

def alternatingValue (agent : Agent) (left : Rational) (positive : Bool) : List Rational → Rat
  | [] => 0
  | right :: rest =>
    let mass := (valueOn agent left right).toRat
    (if positive then mass else -mass) + alternatingValue agent right (!positive) rest

theorem difference_semantics (agent : Agent) (points : List Rational) (valid : agent.all Block.valid = true)
    (denominators : ∀ point ∈ points, 0 < point.denominator) :
    0 < (difference agent points).denominator ∧
    (difference agent points).toRat = alternatingValue agent Rational.zero true (points ++ [Rational.one]) := by
  have fold (ends : List Rational) (state : Rational × Bool × Rational)
      (leftPos : 0 < state.1.denominator) (runningPos : 0 < state.2.2.denominator)
      (good : ∀ point ∈ ends, 0 < point.denominator) :
      let result := ends.foldl (fun state right =>
        let value := valueOn agent state.1 right
        (right, !state.2.1, state.2.2.addRaw (if state.2.1 then value else value.negate))) state
      0 < result.2.2.denominator ∧
        result.2.2.toRat = state.2.2.toRat + alternatingValue agent state.1 state.2.1 ends := by
    induction ends generalizing state with
    | nil => simp [alternatingValue, runningPos]
    | cons right rest ih =>
      have rightPos := good right (by simp)
      let mass := valueOn agent state.1 right
      let signed := if state.2.1 then mass else mass.negate
      have massPos := valueOn_pos agent valid leftPos rightPos
      have signedPos : 0 < signed.denominator := by
        unfold signed
        split <;> exact massPos
      have signedValue : signed.toRat = if state.2.1 then mass.toRat else -mass.toRat := by
        by_cases h : state.2.1 = true <;> simp [signed, h]
      have next := ih (right, !state.2.1, state.2.2.addRaw signed) rightPos
        (Rational.addRaw_pos runningPos signedPos) (fun point hp => good point (by simp [hp]))
      obtain ⟨positive, value⟩ := next
      refine ⟨positive, ?_⟩
      simp only [List.foldl_cons, alternatingValue]
      calc
        _ = (state.2.2.addRaw signed).toRat + alternatingValue agent right (!state.2.1) rest := value
        _ = _ := by rw [Rational.addRaw_toRat runningPos signedPos, signedValue, add_assoc]
  have endsGood : ∀ point ∈ points ++ [Rational.one], 0 < point.denominator := by
    intro point hp
    rcases List.mem_append.mp hp with hp | hp
    · exact denominators point hp
    · simp only [List.mem_singleton] at hp
      subst point
      exact Nat.one_pos
  simpa only [difference, Rational.toRat_zero, zero_add] using
    fold (points ++ [Rational.one]) (Rational.zero, true, Rational.zero) Nat.one_pos Nat.one_pos endsGood

theorem alternatingValue_negate (agent : Agent) (left : Rational) (positive : Bool) (points : List Rational) :
    alternatingValue agent left (!positive) points = -alternatingValue agent left positive points := by
  induction points generalizing left positive with
  | nil => simp [alternatingValue]
  | cons right rest ih =>
    simp only [alternatingValue, ih right (!positive)]
    cases positive <;> simp <;> ring

theorem valueOn_sum_blocks (agent : Agent) {left right : Rational}
    (valid : agent.all Block.valid = true) (lp : 0 < left.denominator) (rp : 0 < right.denominator)
    (order : left.toRat ≤ right.toRat) :
    (valueOn agent left right).toRat = (agent.map fun b => (b.valueOn left right).toRat).sum := by
  rw [valueOn_semantics agent valid lp rp order]
  induction agent with
  | nil => simp [agentPrimitive]
  | cons b rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp valid
    have tailEq := ih tail
    simp only [agentPrimitive, List.map_cons, List.sum_cons] at tailEq ⊢
    rw [b.valueOn_toRat head lp rp order, ← tailEq]
    ring

private theorem alternatingValue_sum_blocks (agent : Agent) (left : Rational) (positive : Bool)
    (ends : List Rational) (valid : agent.all Block.valid = true) (lp : 0 < left.denominator)
    (positiveDenominators : ∀ p ∈ ends, 0 < p.denominator)
    (ordered : (left :: ends).Pairwise (fun a b => a.toRat ≤ b.toRat)) :
    alternatingValue agent left positive ends = (agent.map fun b => alternatingValue [b] left positive ends).sum := by
  induction ends generalizing left positive with
  | nil => induction agent <;> simp_all [alternatingValue]
  | cons right rest ih =>
    have rp := positiveDenominators right List.mem_cons_self
    have order := (List.pairwise_cons.mp ordered).1 right List.mem_cons_self
    rw [alternatingValue, valueOn_sum_blocks agent valid lp rp order, ih right (!positive) rp
      (fun p mem => positiveDenominators p (List.mem_cons_of_mem _ mem)) (List.pairwise_cons.mp ordered).2]
    clear ih
    induction agent with
    | nil => cases positive <;> simp
    | cons b tail add =>
      have ⟨headValid, tailValid⟩ := Bool.and_eq_true_iff.mp valid
      have add' := add tailValid
      have singleton := valueOn_sum_blocks [b] (by simp [headValid]) lp rp order
      simp only [List.map_cons, List.sum_cons] at add' ⊢
      rw [alternatingValue, singleton, ← add']
      cases positive <;> simp <;> ring

theorem difference_sum_blocks (agent : Agent) (cuts : List Rational) (valid : agent.all Block.valid = true)
    (positive : ∀ p ∈ cuts ++ [Rational.one], 0 < p.denominator)
    (ordered : (Rational.zero :: (cuts ++ [Rational.one])).Pairwise (fun a b => a.toRat ≤ b.toRat)) :
    (difference agent cuts).toRat = (agent.map fun b => (difference [b] cuts).toRat).sum := by
  have den p (mem : p ∈ cuts) := positive p (List.mem_append_left _ mem)
  rw [(difference_semantics agent cuts valid den).2, alternatingValue_sum_blocks agent _ _ _ valid (by decide) positive ordered]
  congr 1
  apply List.map_congr_left
  intro b member
  exact (difference_semantics [b] cuts (by simpa using List.all_eq_true.mp valid b member) den).2.symm

theorem orderedCuts_semantics {left : Rational} {cuts : List Rational} (denominator : 0 < left.denominator)
    (ordered : orderedCuts left cuts = true) :
    (∀ p ∈ cuts ++ [Rational.one], 0 < p.denominator) ∧
      (left :: cuts ++ [Rational.one]).Pairwise (fun a b => a.toRat ≤ b.toRat) := by
  induction cuts generalizing left with
  | nil =>
    have bound : left.toRat ≤ Rational.one.toRat := (Rational.le_iff_of_pos denominator (by decide)).mp ordered
    refine ⟨?_, ?_⟩
    · simp [Rational.one]
    · change [left, Rational.one].Pairwise _
      exact List.pairwise_cons.mpr ⟨fun p hp => (List.mem_singleton.mp hp).symm ▸ bound, by simp⟩
  | cons p rest ih =>
    simp only [orderedCuts, Bool.and_eq_true] at ordered
    have pPos : 0 < p.denominator := by
      have hp := ordered.1.1
      simp only [inInterval, Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1.1
    have hp : left.toRat ≤ p.toRat := (Rational.le_iff_of_pos denominator pPos).mp ordered.1.2
    obtain ⟨den, order⟩ := ih pPos ordered.2
    have headOrder := (List.pairwise_cons.mp order).1
    simp only [List.cons_append, List.mem_cons, List.pairwise_cons]
    exact ⟨fun q hq => hq.elim (fun eq => eq ▸ pPos) (den q),
      ⟨fun q hq => hq.elim (fun eq => eq ▸ hp) (fun mem => hp.trans (headOrder q mem)), headOrder, (List.pairwise_cons.mp order).2⟩⟩

theorem balanced_iff_abs {epsilon : Rational} {cuts : List Rational} {agent : Agent}
    (epsilonPos : 0 < epsilon.denominator) (agentOK : agent.all Block.valid = true)
    (cutDenominators : ∀ p ∈ cuts, 0 < p.denominator) :
    balanced epsilon cuts agent = true ↔ |(difference agent cuts).toRat| ≤ epsilon.toRat := by
  let signed := difference agent cuts
  let magnitude : Rational := ⟨Int.ofNat signed.numerator.natAbs, signed.denominator⟩
  have positive : 0 < magnitude.denominator := (difference_semantics agent cuts agentOK cutDenominators).1
  have absolute : magnitude.toRat = |signed.toRat| := by
    rw [Rational.toRat_eq_div, Rational.toRat_eq_div, abs_div]
    simp [magnitude, abs_of_nonneg (show 0 ≤ (signed.denominator : Rat) by positivity)]
  change magnitude.le epsilon = true ↔ _
  rw [Rational.le_iff_of_pos positive epsilonPos, absolute]

end TFNP.ConsensusHalving
