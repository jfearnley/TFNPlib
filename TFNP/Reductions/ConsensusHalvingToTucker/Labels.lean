import TFNP.Reductions.ConsensusHalvingToTucker.Vertices

/-! # The largest-imbalance label selects an agent and its sign -/

namespace TFNP.ConsensusHalving

open PTime.Encoding

private def magnitude (r : Rational) : Rational := ⟨Int.ofNat r.numerator.natAbs, r.denominator⟩

private theorem magnitude_toRat (r : Rational) : (magnitude r).toRat = |r.toRat| := by
  rw [Rational.toRat_eq_div, Rational.toRat_eq_div, abs_div, abs_of_nonneg (by positivity : (0 : Rat) ≤ r.denominator)]
  change (↑(r.numerator.natAbs : Int) : Rat) / r.denominator = _
  rw [Int.natCast_natAbs, Int.cast_abs]

private def scanStep (score : Agent → Rational) (state : Nat × Nat × Rational) (agent : Agent) :
    Nat × Nat × Rational :=
  let candidate := score agent
  if (magnitude candidate).le (magnitude state.2.2) then (state.1 + 1, state.2.1, state.2.2)
  else (state.1 + 1, state.1, candidate)

private def scan (agents : List Agent) (score : Agent → Rational) : Nat × Nat × Rational :=
  agents.foldl (scanStep score) (0, 0, Rational.zero)

private def signWithZero (fallback : Bool) (r : Rational) : Bool :=
  if r.numerator == 0 then fallback else decide (0 < r.numerator)

private theorem chooseLabel_eq_scan (agents : List Agent) (positive : Bool) (cuts : List Rational) :
    chooseLabel (agents, positive, cuts) =
      let result := scan agents (fun a => signedDifference a positive cuts)
      (result.2.1, signWithZero positive result.2.2) := rfl

private theorem signWithZero_eq (fallback : Bool) (r : Rational) (positive : 0 < r.denominator) :
    signWithZero fallback r = if r.toRat = 0 then fallback else decide (0 < r.toRat) := by
  have den : (0 : Rat) < r.denominator := by exact_mod_cast positive
  have zero : r.toRat = 0 ↔ r.numerator = 0 := by
    rw [Rational.toRat_eq_div, div_eq_zero_iff]
    simp [den.ne']
  have above : 0 < r.toRat ↔ 0 < r.numerator := by
    rw [Rational.toRat_eq_div, div_pos_iff_of_pos_right den]
    exact_mod_cast Iff.rfl
  simp [signWithZero, zero, above]

private theorem scan_spec (agents : List Agent) (score : Agent → Rational)
    (positive : ∀ a ∈ agents, 0 < (score a).denominator) (nonempty : agents ≠ []) :
    let s := scan agents score
    0 < s.2.2.denominator ∧
      ∃ bound : s.2.1 < agents.length,
        (score (agents[s.2.1]'bound)).toRat = s.2.2.toRat ∧
        ∀ a ∈ agents, |(score a).toRat| ≤ |s.2.2.toRat| := by
  let init : Nat × Nat × Rational := (0, 0, Rational.zero)
  have loop (seen rest : List Agent) (initial : Nat × Nat × Rational) (length : initial.1 = seen.length)
      (den : 0 < initial.2.2.denominator) (tailDen : ∀ a ∈ rest, 0 < (score a).denominator)
      (witness : ∀ bound : initial.2.1 < seen.length, (score (seen[initial.2.1]'bound)).toRat = initial.2.2.toRat)
      (index : seen ≠ [] → initial.2.1 < seen.length) (empty : seen = [] → initial.2.1 = 0 ∧ initial.2.2.toRat = 0)
      (maximum : ∀ a ∈ seen, |(score a).toRat| ≤ |initial.2.2.toRat|) :
      let s := rest.foldl (scanStep score) initial
      0 < s.2.2.denominator ∧ ((seen ++ rest) ≠ [] →
        ∃ bound : s.2.1 < (seen ++ rest).length,
          (score ((seen ++ rest)[s.2.1]'bound)).toRat = s.2.2.toRat ∧
          ∀ a ∈ seen ++ rest, |(score a).toRat| ≤ |s.2.2.toRat|) := by
    induction rest generalizing seen initial with
    | nil => simpa only [List.foldl_nil, List.append_nil] using
        (And.intro den (fun h => ⟨index h, witness (index h), maximum⟩) : _ ∧ _)
    | cons a rest ih =>
      have aDen := tailDen a (by simp)
      have cmp := Rational.le_iff_of_pos (a := magnitude (score a)) (b := magnitude initial.2.2) aDen den
      rw [magnitude_toRat, magnitude_toRat] at cmp
      have tailOK : ∀ c ∈ rest, 0 < (score c).denominator := fun c h => tailDen c (by simp [h])
      have newLen : (seen ++ [a]).length = seen.length + 1 := by simp
      simp only [List.foldl_cons, scanStep]
      rw [show seen ++ a :: rest = (seen ++ [a]) ++ rest by simp]
      by_cases reuse : (magnitude (score a)).le (magnitude initial.2.2) = true
      · simp only [reuse, ↓reduceIte]
        have maxNew : ∀ c ∈ seen ++ [a], |(score c).toRat| ≤ |initial.2.2.toRat| := by
          intro c mem
          obtain before | rfl := List.mem_append.mp mem |>.imp_right List.mem_singleton.mp
          · exact maximum c before
          · exact cmp.mp reuse
        refine ih (seen ++ [a]) (initial.1 + 1, initial.2.1, initial.2.2) (by simp [length]) den tailOK ?_ ?_
          (by simp) maxNew
        · intro bound
          by_cases previous : seen = []
          · obtain ⟨indexZero, valueZero⟩ := empty previous
            have scoreZero : (score a).toRat = 0 := by
              simpa [valueZero] using cmp.mp reuse
            simpa [previous, indexZero, valueZero] using scoreZero
          · rw [List.getElem_append_left (index previous)]
            exact witness (index previous)
        · intro _
          rw [newLen]
          by_cases previous : seen = []
          · obtain ⟨indexZero, _⟩ := empty previous
            simp [previous, indexZero]
          · exact (index previous).trans_le (Nat.le_succ _)
      · simp only [reuse]
        have wins : |initial.2.2.toRat| ≤ |(score a).toRat| := le_of_not_ge (fun h => reuse (cmp.mpr h))
        refine ih (seen ++ [a]) (initial.1 + 1, initial.1, score a) (by simp [length]) aDen tailOK ?_ ?_
          (by simp) ?_
        · intro bound
          have newIndex : initial.1 = seen.length := length
          simp [newIndex]
        · intro _
          simp [length]
        · intro c mem
          obtain before | rfl := List.mem_append.mp mem |>.imp_right List.mem_singleton.mp
          · exact (maximum c before).trans wins
          · exact le_rfl
  obtain ⟨den, good⟩ := loop [] agents init rfl Nat.one_pos positive (by simp [init]) (by simp)
    (by simp [init]) (by simp)
  exact ⟨den, good (by simpa using nonempty)⟩

private theorem scan_negate (agents : List Agent) (left right : Agent → Rational)
    (valid : ∀ a ∈ agents, 0 < (left a).denominator ∧ 0 < (right a).denominator ∧
      (right a).toRat = -(left a).toRat) :
    (scan agents left).2.1 = (scan agents right).2.1 ∧
      (scan agents right).2.2.toRat = -(scan agents left).2.2.toRat := by
  have go (agents : List Agent) (s t : Nat × Nat × Rational) (sameCount : s.1 = t.1)
      (sameIndex : s.2.1 = t.2.1) (negate : t.2.2.toRat = -s.2.2.toRat)
      (sPos : 0 < s.2.2.denominator) (tPos : 0 < t.2.2.denominator)
      (valid : ∀ a ∈ agents, 0 < (left a).denominator ∧ 0 < (right a).denominator ∧
        (right a).toRat = -(left a).toRat) :
      let l := agents.foldl (scanStep left) s
      let r := agents.foldl (scanStep right) t
      l.2.1 = r.2.1 ∧ r.2.2.toRat = -l.2.2.toRat := by
    induction agents generalizing s t with
    | nil => exact ⟨sameIndex, negate⟩
    | cons a rest ih =>
      obtain ⟨leftPos, rightPos, opposite⟩ := valid a (by simp)
      have tail : ∀ a ∈ rest, 0 < (left a).denominator ∧ 0 < (right a).denominator ∧
          (right a).toRat = -(left a).toRat := fun a h => valid a (by simp [h])
      have cmpLeft := Rational.le_iff_of_pos (a := magnitude (left a)) (b := magnitude s.2.2) leftPos sPos
      have cmpRight := Rational.le_iff_of_pos (a := magnitude (right a)) (b := magnitude t.2.2) rightPos tPos
      rw [magnitude_toRat, magnitude_toRat, opposite, negate, abs_neg, abs_neg] at cmpRight
      rw [magnitude_toRat, magnitude_toRat] at cmpLeft
      simp only [List.foldl_cons, scanStep]
      by_cases h : (magnitude (left a)).le (magnitude s.2.2) = true
      · rw [ite_eq_left h, ite_eq_left (cmpRight.mpr (cmpLeft.mp h))]
        exact ih _ _ (congrArg (· + 1) sameCount) sameIndex negate sPos tPos tail
      · rw [ite_eq_right h, ite_eq_right (fun hr => h (cmpLeft.mpr (cmpRight.mp hr)))]
        exact ih _ _ (congrArg (· + 1) sameCount) sameCount opposite leftPos rightPos tail
  exact go agents _ _ rfl rfl (by simp) Nat.one_pos Nat.one_pos valid

private theorem agent_blocks_valid (x : Instance) (valid : x.valid = true) (a : Agent) (mem : a ∈ x.agents) :
    a.all Block.valid = true := by
  simp only [Instance.valid, Bool.and_eq_true] at valid
  have check := List.all_eq_true.mp valid.2 a mem
  simp only [agentValid, Bool.and_eq_true] at check
  exact check.1

private theorem score_denominator (x : Instance) (valid : x.valid = true) (p : Bits) (a : Agent) (mem : a ∈ x.agents) :
    0 < (signedDifference a (imbalancePartition x p).firstSign (recoverCuts (x, p))).denominator := by
  have den : ∀ point ∈ recoverCuts (x, p), 0 < point.denominator := by
    intro point h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp [mesh]
  have positive := (difference_semantics a _ (agent_blocks_valid x valid a mem) den).1
  unfold signedDifference
  split <;> exact positive

private theorem labelBits_pair (x : Instance) (p : Bits) (nonempty : x.agents ≠ []) :
    let chosen := chooseLabel (x.agents, (imbalancePartition x p).firstSign, recoverCuts (x, p))
    (labelBits (x, p)).headD false = chosen.2 ∧
      (chosen.1 < x.agents.length → Tucker.labelIndex x.agents.length (labelBits (x, p)) = chosen.1) := by
  have decode (bits : Bits) : LocalOpt.unsigned bits.reverse = Kuhn.decodeSlot bits := by
    induction bits with
    | nil => rfl
    | cons b rest ih =>
      rw [List.reverse_cons, LocalOpt.unsigned_append, ih]
      cases b <;> simp [Kuhn.decodeSlot, LocalOpt.unsigned, LocalOpt.unsignedStep, Nat.add_comm]
  generalize hp : chooseLabel (x.agents, (imbalancePartition x p).firstSign, recoverCuts (x, p)) = chosen
  have eq : labelBits (x, p) = match x.agents with
    | [] => []
    | _ :: rest => chosen.2 :: ((Kuhn.writeSlot (rest.map (fun _ => ()), chosen.1)).reverse.map fun b => b != chosen.2) := by
    unfold labelBits
    change (let (index, sign) := chooseLabel (x.agents, (imbalancePartition x p).firstSign, recoverCuts (x, p))
      match x.agents with
      | [] => []
      | _ :: rest => sign :: ((Kuhn.writeSlot (rest.map (fun _ => ()), index)).reverse.map fun b => b != sign)) = _
    rw [hp]
  cases h : x.agents with
  | nil => exact (nonempty h).elim
  | cons a rest =>
    rw [eq, h]
    refine ⟨rfl, ?_⟩
    intro fits
    have bits : chosen.1 < 2 ^ rest.length := by
      have length : chosen.1 ≤ rest.length := by simpa [h] using fits
      exact length.trans_lt Nat.lt_two_pow_self
    have cancel (b s : Bool) : ((b != s) != s) = b := by cases b <;> cases s <;> decide
    have restore (bs : Bits) : (bs.map fun b => b != chosen.2).map (fun b => b != chosen.2) = bs := by
      induction bs with
      | nil => rfl
      | cons b bs ih => simp only [List.map_cons, cancel, ih]
    simp only [Tucker.labelIndex, List.tail_cons, List.headD_cons, restore, Kuhn.writeSlot_eq, List.length_map,
      decode, Kuhn.decodeSlot_encodeSlot _ _ bits]
    exact Nat.mod_eq_of_lt fits

theorem meshLabel_selection (x : Instance) (valid : x.valid = true) (p : Bits) (nonempty : x.agents ≠ []) :
    let idx := Tucker.labelIndex x.agents.length (labelBits (x, p))
    ∃ bound : idx < x.agents.length,
      let score := fun a => (signedDifference a (imbalancePartition x p).firstSign (recoverCuts (x, p))).toRat
      (∀ a ∈ x.agents, |score a| ≤ |score (x.agents[idx]'bound)|) ∧
      (score (x.agents[idx]'bound) ≠ 0 → (labelBits (x, p)).headD false = decide (0 < score (x.agents[idx]'bound))) := by
  let partition := imbalancePartition x p
  let score := fun a => signedDifference a partition.firstSign (recoverCuts (x, p))
  let result := scan x.agents score
  obtain ⟨den, bound, actual, maximal⟩ := scan_spec _ _ (score_denominator x valid p) nonempty
  have pair := labelBits_pair x p nonempty
  rw [chooseLabel_eq_scan] at pair
  have labelIdx := pair.2 bound
  rw [labelIdx]
  refine ⟨bound, ?_, ?_⟩
  · intro a mem
    change |(score a).toRat| ≤ |(score _).toRat|
    rw [actual]
    exact maximal a mem
  · intro nz
    change (score _).toRat ≠ 0 at nz
    rw [actual] at nz
    change (labelBits (x, p)).headD false = decide (0 < (score _).toRat)
    rw [actual, pair.1]
    change signWithZero partition.firstSign result.2.2 = decide (0 < result.2.2.toRat)
    rw [signWithZero_eq _ _ den, ite_eq_right nz]

theorem meshLabels_antipodal (x : Instance) (valid : x.valid = true) (p q : Bits) (nonempty : x.agents ≠ [])
    (antipodal : Tucker.antipodalPair (buildMeshTucker x) p q = true) :
    Tucker.labelIndex x.agents.length (labelBits (x, p)) = Tucker.labelIndex x.agents.length (labelBits (x, q)) ∧
    (labelBits (x, q)).headD false = !(labelBits (x, p)).headD false := by
  obtain ⟨commandsNeg, boundary⟩ := antipodal_commands x p q antipodal
  have meshPos : 0 < mesh x := by simp [mesh]
  let pSign := (imbalancePartition x p).firstSign
  let qSign := (imbalancePartition x q).firstSign
  let pScore := fun a => signedDifference a pSign (recoverCuts (x, p))
  let qScore := fun a => signedDifference a qSign (recoverCuts (x, q))
  have first : qSign = !pSign := by
    have baseline := prefixPartition_antipodal ([] : Agent) rfl (mesh x) meshPos (commands x p) boundary
    simpa only [qSign, pSign, imbalancePartition, commandsNeg] using baseline.1
  have scores : ∀ a ∈ x.agents, (qScore a).toRat = -(pScore a).toRat := by
    intro a present
    have reversal := prefixPartition_antipodal a (agent_blocks_valid x valid a present)
      (mesh x) meshPos (commands x p) boundary
    simp only [pScore, qScore, pSign, qSign, recoverCuts, imbalancePartition, prefixCuts, commandsNeg]
    exact reversal.2
  have pDen := score_denominator x valid p
  have qDen := score_denominator x valid q
  obtain ⟨indexEq, valueEq⟩ := scan_negate x.agents pScore qScore
    (fun a ha => ⟨pDen a ha, qDen a ha, scores a ha⟩)
  obtain ⟨pPositive, pBound, _, _⟩ := scan_spec _ pScore pDen nonempty
  obtain ⟨qPositive, qBound, _, _⟩ := scan_spec _ qScore qDen nonempty
  have pDecode := labelBits_pair x p nonempty
  have qDecode := labelBits_pair x q nonempty
  rw [chooseLabel_eq_scan] at pDecode qDecode
  refine ⟨(pDecode.2 pBound).trans (indexEq.trans (qDecode.2 qBound).symm), ?_⟩
  rw [pDecode.1, qDecode.1]
  change signWithZero qSign (scan x.agents qScore).2.2 = !signWithZero pSign (scan x.agents pScore).2.2
  rw [signWithZero_eq _ _ pPositive, signWithZero_eq _ _ qPositive]
  rw [first, valueEq]
  rcases lt_trichotomy (scan x.agents pScore).2.2.toRat 0 with negative | zero | positive
  · simp [negative.ne, negative, not_lt_of_ge negative.le]
  · simp [zero]
  · simp [positive.ne', positive, not_lt_of_ge positive.le]

end TFNP.ConsensusHalving
