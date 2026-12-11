import TFNP.Reductions.RePolymatrixToReBimatrix.RecoveredProfile

/-!
# Source polymatrix payoffs of the recovered profile

The nonzero matrices in a primary pair are in bijection with the source
player's incoming arcs. Each matrix has the same conditional opponent
probability in the recovered profile. Reindexing the unweighted payoff
comparison along this bijection gives the source verifier's gain inequality.
-/

namespace TFNP.RePolymatrixToReBimatrix

open Polymatrix

private theorem matrixBetween_of_edge (x : RePolymatrix.Instance) (e : Edge₂)
    (he : e ∈ x.val.game.edges) :
    matrixBetween x.val.game.edges (some e.left) (some e.right) = e.leftPayoff := by
  cases found : x.val.game.edges.find? (fun f => f.left == e.left && f.right == e.right) with
  | none => exact ((List.find?_eq_none.mp found) e he (by simp)).elim
  | some f =>
    have hf := List.mem_of_find?_eq_some found
    have ends := List.find?_some found
    have same : RePolymatrix.arc f = RePolymatrix.arc e := by
      simpa only [RePolymatrix.arc, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq] using ends
    rw [matrixBetween, found, List.inj_on_of_nodup_map x.property.2.2.1 hf he same]

private theorem opponent_mem (x : RePolymatrix.Instance) {i : Nat} {e : Edge₂}
    (belongs : e ∈ x.val.game.edges) (left : e.left = i) :
    e.right ∈ side x.val (!colorAt x.val.colors i) := by
  have colors := (x.property.2.1 e belongs).1
  simp only [Edge₂.validColors, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at colors
  rw [left] at colors
  have eq : colorAt x.val.colors e.right = !colorAt x.val.colors i := by
    cases h : colorAt x.val.colors i <;> cases r : colorAt x.val.colors e.right <;> simp_all
  rw [← eq]
  exact side_mem _ colors.1.2

private theorem incoming_gain (x : RePolymatrix.Instance) (q : Nat → Rat) (i : Nat) :
    x.val.game.gain q i =
      ((x.val.game.edges.filter fun e => e.left == i).map fun e => e.leftPayoff.gain (q e.right)).sum := by
  have zero (e : Edge₂) (he : e ∈ x.val.game.edges) : e.rightPayoff = Matrix₂.zero :=
    (x.property.2.1 e he).2.2
  unfold TwoActionGame.gain
  generalize x.val.game.edges = edges at zero ⊢
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    have tail := ih (fun f hf => zero f (List.mem_cons_of_mem _ hf))
    have none := zero e (List.mem_cons_self ..)
    rw [List.map_cons, List.sum_cons, tail]
    by_cases left : e.left = i
    · simp [Edge₂.gain, left]
    · simp [Edge₂.gain, left, Ne.symm left, none, Matrix₂.zero_gain]

private theorem recovered_gain_eq (x : RePolymatrix.Instance) (p : Profile) (ε : Rat)
    (mixed : checkMixedProfile (buildGame x.val) p = true)
    (supported : (buildGame x.val).WellSupported ε p.toRat)
    (small : ε < lowerMass (sideSize x.val) / 3) {i : Nat} (hi : i < x.val.game.players.length) :
    let player := colorAt x.val.colors i
    let j := (side x.val player).idxOf i
    let q := conditionedOne (sideSize x.val) (p.toRat (!player).toNat)
    x.val.game.gain (fun k => (probabilityAt (recoverProfile (x.val, p)) k).toRat) i =
      ((primaryNeighbors x.val player j).map (fun k => (primaryMatrix x.val player j k).gain (q k))).sum := by
  dsimp only
  let player := colorAt x.val.colors i
  let j := (side x.val player).idxOf i
  let opponents := side x.val (!player)
  let idx := fun e : Edge₂ => opponents.idxOf e.right
  let incoming := x.val.game.edges.filter fun e => e.left == i
  let neighbors := primaryNeighbors x.val player j
  let q := conditionedOne (sideSize x.val) (p.toRat (!player).toNat)
  have owner : (side x.val player)[j]? = some i := List.getElem?_idxOf (side_mem _ hi)
  have edgeAt (e : Edge₂) (he : e ∈ incoming) : e ∈ x.val.game.edges ∧ e.left = i := by
    have h := List.mem_filter.mp he
    exact ⟨h.1, beq_iff_eq.mp h.2⟩
  have read (e : Edge₂) (he : e ∈ incoming) : opponents[idx e]? = some e.right :=
    List.getElem?_idxOf (opponent_mem x (edgeAt e he).1 (edgeAt e he).2)
  have matrix (e : Edge₂) (he : e ∈ incoming) : primaryMatrix x.val player j (idx e) = e.leftPayoff := by
    unfold primaryMatrix
    rw [owner, show (side x.val (!player))[idx e]? = some e.right from read e he, ← (edgeAt e he).2]
    exact matrixBetween_of_edge x e (edgeAt e he).1
  have distinct : (incoming.map idx).Nodup := by
    apply List.Nodup.map_on _ ((x.property.2.2.1.of_map _).filter _)
    intro e he f hf h
    have same : e.right = f.right := Option.some.inj ((read e he).symm.trans (h ▸ read f hf))
    apply List.inj_on_of_nodup_map x.property.2.2.1 (edgeAt e he).1 (edgeAt f hf).1
    exact Prod.ext ((edgeAt e he).2.trans (edgeAt f hf).2.symm) same
  have indices : (incoming.map idx).Perm neighbors := by
    apply (List.perm_ext_iff_of_nodup distinct (List.nodup_range.filter _)).mpr
    intro k
    constructor
    · intro h
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      have el := (List.getElem?_eq_some_iff.mp (read e he)).choose
      have inside := el.trans_le (side_length_le x.val (!player))
      have nz : primaryMatrix x.val player j (idx e) ≠ Matrix₂.zero := by
        rw [matrix e he]
        exact (x.property.2.1 e (edgeAt e he).1).2.1.2.2
      exact List.mem_filter.mpr ⟨List.mem_range.mpr inside, decide_eq_true nz⟩
    · intro h
      have nz := of_decide_eq_true (List.mem_filter.mp h).2
      obtain ⟨e, he, left, right, _⟩ := matrixBetween_arc _ _ _ nz
      have eq : e.left = i := Option.some.inj (left.symm.trans owner)
      have member : e ∈ incoming := List.mem_filter.mpr ⟨he, beq_iff_eq.mpr eq⟩
      have right' : opponents[k]? = some e.right := right
      have el := (List.getElem?_eq_some_iff.mp (read e member)).choose
      have atRank := (List.nodup_range.filter _).getElem?_inj (j := k) el
      exact List.mem_map.mpr ⟨e, member, atRank.mp ((read e member).trans right'.symm)⟩
  rw [incoming_gain]
  let term := fun k => (primaryMatrix x.val player j k).gain (q k)
  change (incoming.map _).sum = (neighbors.map term).sum
  rw [← (indices.map term).sum_eq, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have colors := (x.property.2.1 e (edgeAt e he).1).1
  simp only [Edge₂.validColors, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at colors
  have colorEq : colorAt x.val.colors e.right = !player :=
    beq_iff_eq.mp (List.mem_filter.mp (opponent_mem x (edgeAt e he).1 (edgeAt e he).2)).2
  have prob := recoverProfile_conditioned x p ε mixed supported small colors.1.2
  rw [colorEq] at prob
  change (probabilityAt (recoverProfile (x.val, p)) e.right).toRat = q (idx e) at prob
  simp only [Function.comp_def, term, matrix e he, prob]

private theorem list_sum_neg (l : List Nat) (f : Nat → Rat) :
    (l.map (fun j => -f j)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons j rest ih => simp [ih, add_comm]

theorem recoverProfile_wellSupported (x : RePolymatrix.Instance) (p : Profile) (ε : Rat)
    (mixed : checkMixedProfile (buildGame x.val) p = true)
    (supported : (buildGame x.val).WellSupported ε p.toRat)
    (small : ε < lowerMass (sideSize x.val) / 3) (nonnegative : 0 ≤ ε)
    {i : Nat} (hi : i < x.val.game.players.length) :
    let q := fun k => (probabilityAt (recoverProfile (x.val, p)) k).toRat
    WellSupported (24 * (indexCount (sideSize x.val) : Rat) * ε) (q i) (x.val.game.gain q i) := by
  dsimp only
  rw [recoverProfile_conditioned x p ε mixed supported small hi, recovered_gain_eq x p ε mixed supported small hi]
  let n := sideSize x.val
  let player := colorAt x.val.colors i
  let j := (side x.val player).idxOf i
  have inside : j < n := side_rank_lt _ hi
  have jIndex : j < indexCount n := by unfold indexCount; omega
  have mixedSem := checkMixedProfile_sound _ _ mixed
  have mass := (lowerMass_pos n).trans_le (equilibrium_mass_bound x p.toRat ε mixedSem supported small player j jIndex)
  refine ⟨?_, ?_⟩
  · intro positive
    have play : 0 < p.toRat player.toNat (movePosition n (.primary j true)) := by
      rw [← conditioned_factor _ _ inside mass true]
      exact mul_pos mass positive
    have bound := conditioned_payoff_gap x p.toRat ε mixedSem supported small nonnegative player inside true false play
    dsimp only at bound
    rw [← list_sum_neg]
    simp only [Matrix₂.gain, neg_sub]
    exact bound
  · intro below
    have play : 0 < p.toRat player.toNat (movePosition n (.primary j false)) := by
      rw [← conditioned_factor _ _ inside mass false]
      exact mul_pos mass (sub_pos.mpr below)
    exact conditioned_payoff_gap x p.toRat ε mixedSem supported small nonnegative player inside false true play

/-- Recovery gives a verified polymatrix equilibrium from any checked
well-supported profile of the constructed game. -/
theorem recoverProfile_checkProfile (δ : Rational) (threshold : δ.toRat < 1 / 2)
    (x : RePolymatrix.Instance) (p : Profile)
    (checked : checkSupportedProfile (buildData δ x.val).tolerance (buildGame x.val) p = true) :
    RePolymatrix.checkProfile δ.normalize x.val.game (recoverProfile (x.val, p)) = true := by
  let n := sideSize x.val
  let tolerance := (buildData δ x.val).tolerance
  let ε := tolerance.toRat
  have valid : tolerance.valid = true := Rational.normalize_valid _
  obtain ⟨mixed, supported⟩ := (checkSupportedProfile_iff tolerance _ _ (buildGame_valid x)
    ((Rational.valid_iff _).mp valid).1).mp checked
  have mPos : (0 : Rat) < (moveCount n : Rat) := by unfold moveCount; positivity
  have nPos : (0 : Rat) < (indexCount n : Rat) := by unfold indexCount; positivity
  have denom : (0 : Rat) < 24 * (moveCount n : Rat) := by positivity
  have count : (indexCount n : Rat) ≤ moveCount n := by
    exact_mod_cast (show indexCount n ≤ moveCount n by unfold indexCount moveCount; omega)
  have toleranceEq : ε = δ.toRat / (24 * (moveCount n : Rat)) := by
    have ⟨left, right⟩ := buildGame_actionCount x.val
    exact (buildData_tolerance δ x.val).trans (by
      simp only [bimatrixAccuracy, BimatrixNash.Data.actionCount, buildData, left, right, max_self]
      rfl)
  have small : ε < lowerMass n / 3 := by
    rw [toleranceEq, div_lt_iff₀ denom]
    apply threshold.trans_le
    calc
      (1 : Rat) / 2 = lowerMass n / 3 * (24 * (indexCount n : Rat)) := by
        unfold lowerMass
        field_simp
        norm_num
      _ ≤ lowerMass n / 3 * (24 * (moveCount n : Rat)) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (lowerMass_pos n).le (by norm_num))
  have nonnegative : 0 ≤ ε := by
    have mixedSem := checkMixedProfile_sound _ _ mixed
    have inside : n < indexCount n := by unfold indexCount; omega
    have mass := equilibrium_mass_bound x p.toRat ε mixedSem supported small false n inside
    have positive := (lowerMass_pos n).trans_le mass
    rw [groupMass, ite_eq_right (Nat.lt_irrefl _)] at positive
    have a := secondary_mem_moves (Nat.le_refl n) inside
    have h := actionPayoffAt_gap x.val p.toRat ε supported false a a positive
    simpa only [sub_self] using h
  have gapLe : 24 * (indexCount n : Rat) * ε ≤ δ.toRat := by
    calc
      _ ≤ (24 * (moveCount n : Rat)) * ε := mul_le_mul_of_nonneg_right (by linarith) nonnegative
      _ = δ.toRat := by
        rw [toleranceEq, mul_comm (24 * (moveCount n : Rat)), div_mul_cancel₀ _ denom.ne']
  apply (RePolymatrix.checkProfile_iff δ.normalize x _).mpr
  refine ⟨Rational.normalize_valid _, recoverProfile_length _ _,
    recoverProfile_probabilities x p ε mixed supported small, ?_, ?_⟩
  · intro e he
    have m := matrixBetween_valid x (some e.left) (some e.right)
    rw [matrixBetween_of_edge x e he] at m
    rw [Edge₂.validPayoffs, m, (x.property.2.1 e he).2.2]
    simp [Matrix₂.valid, Matrix₂.zero, Rational.zero, Rational.valid_iff]
  · intro i hi
    have recovered := recoverProfile_wellSupported x p ε mixed supported small nonnegative hi
    change (_ → _ ≤ δ.normalize.toRat) ∧ (_ → _ ≤ δ.normalize.toRat)
    rw [Rational.normalize_toRat]
    exact ⟨fun h => (recovered.1 h).trans gapLe, fun h => (recovered.2 h).trans gapLe⟩

end TFNP.RePolymatrixToReBimatrix
