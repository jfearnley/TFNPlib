import TFNP.Reductions.RePolymatrixToReBimatrix.ExpectedPayoffs
import TFNP.Reductions.RePolymatrixToReBimatrix.MassBounds
import TFNP.Reductions.RePolymatrixToReBimatrix.PrimaryBlock

/-!
# Mass bounds for well-supported equilibria of the constructed game

If an index has very small mass, every action at its cyclic partner
falls outside the other player's support. By cycling through the indices,
this gives a positive lower bound at every index. Comparing supported
secondary actions then bounds the difference between any two primary
masses. These are Lemmas 2 and 3 of the paper.
-/

namespace TFNP.RePolymatrixToReBimatrix

open Polymatrix
open RestrictedPolymatrixWSNE (GameData)
open scoped BigOperators

private theorem action_bound (x : GameData) (player : Bool) {a : Move}
    (inside : a ∈ moves (sideSize x)) :
    movePosition (sideSize x) a < (buildGame x).actionCount player.toNat := by
  have ⟨left, right⟩ := buildGame_actionCount x
  cases player <;> simpa only [Bool.toNat_false, Bool.toNat_true, left, right] using movePosition_lt inside

theorem action_nonnegative (x : GameData) (p : Nat → Nat → Rat)
    (mixed : (buildGame x).MixedProfile p) (player : Bool) {a : Move}
    (inside : a ∈ moves (sideSize x)) : 0 ≤ p player.toNat (movePosition (sideSize x) a) := by
  have playerBound : player.toNat < (buildGame x).actions.length := by cases player <;> change _ < 2 <;> decide
  exact (mixed _ playerBound).1 _ (action_bound x player inside)

theorem actionPayoffAt_gap (x : GameData) (p : Nat → Nat → Rat) (ε : Rat)
    (supported : (buildGame x).WellSupported ε p) (player : Bool) {a b : Move}
    (ha : a ∈ moves (sideSize x)) (hb : b ∈ moves (sideSize x))
    (played : 0 < p player.toNat (movePosition (sideSize x) a)) :
    actionPayoffAt x p player b - actionPayoffAt x p player a ≤ ε := by
  have playerBound : player.toNat < (buildGame x).actions.length := by cases player <;> change _ < 2 <;> decide
  exact supported _ playerBound _ (action_bound x player ha) _ (action_bound x player hb) played

theorem smallPayoff_bounds {q : Rational} (small : ReBimatrix.SmallPayoff q) :
    0 ≤ q.toRat ∧ q.toRat ≤ 2 := by
  rcases small with rfl | rfl | rfl <;> norm_num [Rational.toRat_eq_div, Rational.zero, Rational.one]

theorem primaryContribution_zero (n : Nat) (q : Nat → Rat) (a : Bool) (j : Nat) :
    primaryContribution n q Matrix₂.zero a j = 0 := by
  cases a <;> simp [primaryContribution, Matrix₂.entry, Matrix₂.zero]

theorem primary_sum_restrict (x : GameData) (player : Bool) (q : Nat → Rat) (i : Nat) (a : Bool) :
    (∑ j ∈ Finset.range (sideSize x), primaryContribution (sideSize x) q (primaryMatrix x player i j) a j) =
      ((primaryNeighbors x player i).map
        (fun j => primaryContribution (sideSize x) q (primaryMatrix x player i j) a j)).sum := by
  have distinct : (primaryNeighbors x player i).Nodup := List.nodup_range.filter _
  rw [← List.sum_toFinset _ distinct]
  have eq : (primaryNeighbors x player i).toFinset =
      (Finset.range (sideSize x)).filter (fun j => primaryMatrix x player i j ≠ Matrix₂.zero) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    simp only [primaryNeighbors, List.mem_filter, List.mem_range, decide_eq_true_eq, primaryMatrix]
  rw [eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases zero : primaryMatrix x player i j = Matrix₂.zero
  · simp [zero, primaryContribution_zero]
  · simp [zero]

private theorem primaryContribution_bounds (x : RePolymatrix.Instance) (p : Nat → Nat → Rat)
    (mixed : (buildGame x.val).MixedProfile p) (player : Bool) (i j : Nat)
    (hj : j < sideSize x.val) (a : Bool) :
    let n := sideSize x.val
    let q := p (!player).toNat
    let c := primaryContribution n q (primaryMatrix x.val player i j) a j
    0 ≤ c ∧ c ≤ 2 * groupMass n q j := by
  dsimp only
  have low := action_nonnegative x.val p mixed (!player) (primary_mem_moves hj false)
  have high := action_nonnegative x.val p mixed (!player) (primary_mem_moves hj true)
  have c₀ := smallPayoff_bounds (primary_small x (side x.val player)[i]? (side x.val (!player))[j]? a false)
  have c₁ := smallPayoff_bounds (primary_small x (side x.val player)[i]? (side x.val (!player))[j]? a true)
  refine ⟨add_nonneg (mul_nonneg low c₀.1) (mul_nonneg high c₁.1), ?_⟩
  have l := mul_le_mul_of_nonneg_left c₀.2 low
  have h := mul_le_mul_of_nonneg_left c₁.2 high
  unfold primaryContribution primaryMatrix
  rw [groupMass, ite_eq_left hj]
  simp only [movePosition, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at l h ⊢
  linarith

/-- The cyclic response index, inverse to the shift used in the payoff matrix. -/
private def responseIndex (n : Nat) (player : Bool) (j : Nat) : Nat :=
  shiftIndex n (if player then n + 2 else n + 1) j

private theorem response_lt (n : Nat) (player : Bool) (j : Nat) :
    responseIndex n player j < indexCount n := shiftIndex_in_range ..

private theorem response_shift (n : Nat) (player : Bool) {j : Nat} (inside : j < indexCount n) :
    shiftIndex n (payoffOffset n player) (responseIndex n player j) = j := by
  have left : shiftIndex n (n + 1) (shiftIndex n (n + 1) j) = j := by
    simpa only [show indexCount n - (n + 1) = n + 1 by unfold indexCount; omega] using
      shiftIndex_inverse n (n + 1) j (by unfold indexCount; omega) inside
  have right : shiftIndex n n (shiftIndex n (n + 2) j) = j := by
    simpa only [show indexCount n - (n + 2) = n by unfold indexCount; omega] using
      shiftIndex_inverse n (n + 2) j (by unfold indexCount; omega) inside
  cases player
  · exact left
  · exact right

private theorem response_secondary (n : Nat) (player : Bool) {j : Nat} (primary : j < n) :
    n ≤ responseIndex n player j :=
  primary_shifts_to_secondary n _ j (by cases player <;> simp) (by cases player <;> simp) primary

private theorem secondary_response_payoff (x : GameData) (p : Nat → Nat → Rat) (player : Bool)
    {j : Nat} (inside : j < indexCount (sideSize x)) (secondary : sideSize x ≤ responseIndex (sideSize x) player j) :
    actionPayoffAt x p player (.secondary (responseIndex (sideSize x) player j)) =
      (if j < sideSize x then 8 else 1) * groupMass (sideSize x) (p (!player).toNat) j := by
  rw [actionPayoffAt_secondary _ _ _ secondary (response_lt ..), response_shift _ _ inside]

private theorem large_action (x : RePolymatrix.Instance) (p : Nat → Nat → Rat)
    (mixed : (buildGame x.val).MixedProfile p) (player : Bool) :
    ∃ a ∈ moves (sideSize x.val), 16 * lowerMass (sideSize x.val) ≤ actionPayoffAt x.val p player a := by
  let n := sideSize x.val
  let q := p (!player).toNat
  have nonempty : (Finset.range (indexCount n)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by unfold indexCount; omega)⟩
  obtain ⟨j, hj, maximal⟩ := Finset.exists_max_image _ (groupMass n q) nonempty
  have total := groupMass_sum_of_mixed x.val p mixed (!player).toNat (by cases player <;> decide)
  have upper := Finset.sum_le_sum (g := fun _ => groupMass n q j) maximal
  change (∑ k ∈ Finset.range (indexCount n), groupMass n q k) = 1 at total
  rw [total, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at upper
  have cardPos : (0 : Rat) < (indexCount n : Rat) := by unfold indexCount; positivity
  have identity : (indexCount n : Rat) * (16 * lowerMass n) = 1 := by
    unfold lowerMass
    field_simp
  have large : 16 * lowerMass n ≤ groupMass n q j :=
    le_of_mul_le_mul_left (by rwa [identity]) cardPos
  have inside := Finset.mem_range.mp hj
  let i := responseIndex n player j
  by_cases primary : i < n
  · refine ⟨.primary i false, primary_mem_moves primary false, ?_⟩
    rw [actionPayoffAt_primary _ _ _ primary, response_shift _ _ inside]
    have nonnegative := Finset.sum_nonneg fun k hk =>
      (primaryContribution_bounds x p mixed player i k (Finset.mem_range.mp hk) false).1
    linarith
  · have secondary := Nat.le_of_not_gt primary
    refine ⟨.secondary i, secondary_mem_moves secondary (response_lt ..), ?_⟩
    rw [secondary_response_payoff _ _ _ inside secondary]
    change 16 * lowerMass n ≤ (if j < n then 8 else 1) * groupMass n q j
    by_cases ahead : j < n
    · have pos := lowerMass_pos n
      rw [ite_eq_left ahead]
      linarith
    · simpa only [ite_eq_right ahead, one_mul] using large

private theorem primaryBlock_payoff_le (x : RePolymatrix.Instance) (p : Nat → Nat → Rat)
    (mixed : (buildGame x.val).MixedProfile p) (player : Bool) (i : Nat) (a : Bool) (M : Rat)
    (nonnegative : 0 ≤ M) (upper : ∀ j < sideSize x.val, groupMass (sideSize x.val) (p (!player).toNat) j ≤ M) :
    (∑ j ∈ Finset.range (sideSize x.val),
      primaryContribution (sideSize x.val) (p (!player).toNat) (primaryMatrix x.val player i j) a j) ≤ 4 * M := by
  rw [primary_sum_restrict]
  let indices := primaryNeighbors x.val player i
  have term (j : Nat) (inside : j ∈ indices) :
      primaryContribution (sideSize x.val) (p (!player).toNat) (primaryMatrix x.val player i j) a j ≤ 2 * M := by
    have range := List.mem_range.mp (List.mem_filter.mp inside).1
    exact (primaryContribution_bounds x p mixed player i j range a).2.trans (by linarith [upper j range])
  have sum := List.sum_le_sum (g := Function.const Nat (2 * M)) term
  rw [List.map_const, List.sum_replicate, nsmul_eq_mul] at sum
  have card : (indices.length : Rat) ≤ 2 := by exact_mod_cast primaryNeighbors_length x player i
  have scale := mul_le_mul_of_nonneg_right card (show 0 ≤ 2 * M by positivity)
  linarith

/-- If an opponent index receives too little mass, both pure actions at
its primary partner (or the single secondary partner) are unplayed. -/
private theorem response_mass_zero (x : RePolymatrix.Instance) (p : Nat → Nat → Rat) (ε : Rat)
    (mixed : (buildGame x.val).MixedProfile p) (supported : (buildGame x.val).WellSupported ε p)
    (small : ε < lowerMass (sideSize x.val) / 3) (player : Bool) {j : Nat}
    (hj : j < indexCount (sideSize x.val))
    (low : groupMass (sideSize x.val) (p (!player).toNat) j < lowerMass (sideSize x.val)) :
    groupMass (sideSize x.val) (p player.toNat) (responseIndex (sideSize x.val) player j) = 0 := by
  let n := sideSize x.val
  let q := p (!player).toNat
  let i := responseIndex n player j
  obtain ⟨best, bestMem, bestFloor⟩ := large_action x p mixed player
  have zero {a : Move} (ha : a ∈ moves n)
      (better : ∃ b ∈ moves n, ε < actionPayoffAt x.val p player b - actionPayoffAt x.val p player a) :
      p player.toNat (movePosition n a) = 0 := by
    apply le_antisymm _ (action_nonnegative x.val p mixed player ha)
    by_contra! positive
    obtain ⟨b, hb, gap⟩ := better
    exact (not_lt_of_ge (actionPayoffAt_gap x.val p ε supported player ha hb positive)) gap
  have positive := lowerMass_pos n
  change groupMass n (p player.toNat) i = 0
  by_cases primary : i < n
  · have nonempty : (Finset.range n).Nonempty := ⟨i, Finset.mem_range.mpr primary⟩
    obtain ⟨k, hk, maxK⟩ := Finset.exists_max_image _ (groupMass n q) nonempty
    have inside := Finset.mem_range.mp hk
    have nonnegative : 0 ≤ groupMass n q k := by
      rw [groupMass, ite_eq_left inside]
      exact add_nonneg
        (action_nonnegative x.val p mixed (!player) (primary_mem_moves inside false))
        (action_nonnegative x.val p mixed (!player) (primary_mem_moves inside true))
    let witness := Move.secondary (responseIndex n player k)
    have sec := response_secondary n player inside
    have witnessMem : witness ∈ moves n := secondary_mem_moves sec (response_lt ..)
    have kIndex : k < indexCount n := by unfold indexCount; omega
    have witnessPay : actionPayoffAt x.val p player witness = 8 * groupMass n q k := by
      have h := secondary_response_payoff x.val p player kIndex sec
      change actionPayoffAt x.val p player witness = (if k < n then 8 else 1) * groupMass n q k at h
      rwa [ite_eq_left inside] at h
    have excluded (a : Bool) : p player.toNat (movePosition n (.primary i a)) = 0 := by
      have cap : actionPayoffAt x.val p player (.primary i a) ≤ 4 * groupMass n q k + lowerMass n := by
        rw [actionPayoffAt_primary _ _ _ primary, response_shift _ _ hj]
        exact add_le_add (primaryBlock_payoff_le x p mixed player i a _ nonnegative
          (fun m hm => maxK m (Finset.mem_range.mpr hm))) low.le
      apply zero (primary_mem_moves primary a)
      rcases primary_exclusion small cap witnessPay.ge bestFloor with gap | gap
      · exact ⟨witness, witnessMem, gap⟩
      · exact ⟨best, bestMem, gap⟩
    rw [groupMass, ite_eq_left primary]
    exact (congrArg₂ (· + ·) (excluded false) (excluded true)).trans (by norm_num)
  · have secondary := Nat.le_of_not_gt primary
    have inside := response_lt n player j
    rw [groupMass, ite_eq_right primary]
    apply zero (secondary_mem_moves secondary inside)
    refine ⟨best, bestMem, ?_⟩
    rw [secondary_response_payoff _ _ _ hj secondary]
    by_cases ahead : j < n
    · rw [ite_eq_left ahead]
      linarith
    · rw [ite_eq_right ahead, one_mul]
      linarith

theorem equilibrium_mass_bound (x : RePolymatrix.Instance) (p : Nat → Nat → Rat) (ε : Rat)
    (mixed : (buildGame x.val).MixedProfile p) (supported : (buildGame x.val).WellSupported ε p)
    (small : ε < lowerMass (sideSize x.val) / 3) :
    ∀ (player : Bool) (j : Nat), j < indexCount (sideSize x.val) →
      lowerMass (sideSize x.val) ≤ groupMass (sideSize x.val) (p player.toNat) j := by
  let n := sideSize x.val
  have bounds := index_mass_bound n (groupMass n (p 0)) (groupMass n (p 1))
    (groupMass_sum_of_mixed x.val p mixed 0 (by decide))
    (fun i hi low => lt_of_eq_of_lt (response_mass_zero x p ε mixed supported small true hi low) (lowerMass_pos n))
    (fun j hj low => lt_of_eq_of_lt (response_mass_zero x p ε mixed supported small false hj low) (lowerMass_pos n))
  intro player j inside
  cases player
  · exact bounds.1 j inside
  · exact bounds.2 j inside

theorem equilibrium_primary_masses_close (x : RePolymatrix.Instance) (p : Nat → Nat → Rat) (ε : Rat)
    (mixed : (buildGame x.val).MixedProfile p) (supported : (buildGame x.val).WellSupported ε p)
    (small : ε < lowerMass (sideSize x.val) / 3)
    (player : Bool) {i j : Nat} (hi : i < sideSize x.val) (hj : j < sideSize x.val) :
    |groupMass (sideSize x.val) (p player.toNat) i - groupMass (sideSize x.val) (p player.toNat) j| ≤ ε / 8 := by
  let n := sideSize x.val
  let responder := !player
  let q := p player.toNat
  have h (k : Nat) (hk : k < n) :
      let l := responseIndex n responder k
      (.secondary l : Move) ∈ moves n ∧
      0 < p responder.toNat (movePosition n (.secondary l)) ∧
      actionPayoffAt x.val p responder (.secondary l) = 8 * groupMass n q k := by
    dsimp only
    let l := responseIndex n responder k
    have inside := response_lt n responder k
    have sec := response_secondary n responder hk
    have kIndex : k < indexCount n := by unfold indexCount; omega
    have mass := equilibrium_mass_bound x p ε mixed supported small responder l inside
    have played := lt_of_lt_of_le (lowerMass_pos n) mass
    rw [groupMass, ite_eq_right (Nat.not_lt.mpr sec)] at played
    refine ⟨secondary_mem_moves sec inside, played, ?_⟩
    have pay := secondary_response_payoff x.val p responder kIndex sec
    change actionPayoffAt x.val p responder (.secondary l) =
      (if k < n then 8 else 1) * groupMass n (p (!!player).toNat) k at pay
    simpa only [Bool.not_not, ite_eq_left hk] using pay
  obtain ⟨memI, playI, payI⟩ := h i hi
  obtain ⟨memJ, playJ, payJ⟩ := h j hj
  have ij := actionPayoffAt_gap x.val p ε supported responder memI memJ playI
  have ji := actionPayoffAt_gap x.val p ε supported responder memJ memI playJ
  rw [payI, payJ] at ij
  rw [payJ, payI] at ji
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TFNP.RePolymatrixToReBimatrix
