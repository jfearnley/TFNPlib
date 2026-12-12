import TFNP.Data.Polymatrix.NashConversion
import TFNP.Data.Polymatrix.Agreement

/-!
# Executable Nash to well-supported conversion

Compute the original pure-action payoffs once per player. Move the
discarded probability mass to a best response and normalize the resulting
rational probability. Both players use the original opponent strategy
when computing their payoffs.
-/

namespace TFNP.Polymatrix.NashConversion

open scoped BigOperators

private def prefer (scores : List Rational) (best a : Nat) : Nat :=
  if (probabilityAt scores best).le (probabilityAt scores a) then a else best

/-- On a nonempty list of payoffs return an index attaining the maximum. -/
def bestAction (scores : List Rational) : Nat :=
  (List.range scores.length).foldl (prefer scores) 0

private theorem prefer_spec (scores : List Rational) (best a : Nat) (hb : best < scores.length)
    (ha : a < scores.length) (positive : ∀ j < scores.length, 0 < (probabilityAt scores j).denominator) :
    prefer scores best a < scores.length ∧
      (probabilityAt scores best).toRat ≤ (probabilityAt scores (prefer scores best a)).toRat ∧
      (probabilityAt scores a).toRat ≤ (probabilityAt scores (prefer scores best a)).toRat := by
  by_cases cmp : (probabilityAt scores best).le (probabilityAt scores a) = true
  · simp only [prefer, cmp, ite_true]
    exact ⟨ha, (Rational.le_iff_of_pos (positive best hb) (positive a ha)).mp cmp, le_rfl⟩
  · have lower : (probabilityAt scores a).toRat ≤ (probabilityAt scores best).toRat :=
      le_of_lt (lt_of_not_ge (fun le => cmp ((Rational.le_iff_of_pos (positive best hb) (positive a ha)).mpr le)))
    simp only [prefer, cmp]
    exact ⟨hb, le_rfl, lower⟩

private theorem foldBest_spec (scores : List Rational)
    (positive : ∀ j < scores.length, 0 < (probabilityAt scores j).denominator)
    (indices : List Nat) (valid : ∀ j ∈ indices, j < scores.length)
    (initial : Nat) (inside : initial < scores.length) :
    let best := indices.foldl (prefer scores) initial
    best < scores.length ∧ ∀ j, j = initial ∨ j ∈ indices →
      (probabilityAt scores j).toRat ≤ (probabilityAt scores best).toRat := by
  induction indices generalizing initial with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, or_false]
    exact ⟨inside, fun j eq => eq ▸ le_rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    have choose := prefer_spec scores initial a inside (valid a (List.mem_cons_self ..)) positive
    have bound := ih (fun j hj => valid j (List.mem_cons_of_mem a hj)) _ choose.1
    have trans := bound.2 _ (Or.inl rfl)
    refine ⟨bound.1, fun j hj => ?_⟩
    rcases hj with rfl | hj
    · exact choose.2.1.trans trans
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact choose.2.2.trans trans
      · exact bound.2 j (Or.inr hj)

theorem bestAction_spec (scores : List Rational) (nonempty : 0 < scores.length)
    (positive : ∀ j < scores.length, 0 < (probabilityAt scores j).denominator) :
    bestAction scores < scores.length ∧ ∀ j < scores.length,
      (probabilityAt scores j).toRat ≤ (probabilityAt scores (bestAction scores)).toRat := by
  have h := foldBest_spec scores positive (List.range scores.length)
    (fun j hj => List.mem_range.mp hj) 0 nonempty
  exact ⟨h.1, fun j hj => h.2 j (Or.inr (List.mem_range.mpr hj))⟩

private def nearBest (half best payoff : Rational) : Bool :=
  (best.subRaw payoff).le half

private theorem nearBest_spec {ε best payoff : Rational} (epsPos : 0 < ε.denominator)
    (bestPos : 0 < best.denominator) (payoffPos : 0 < payoff.denominator) :
    nearBest (ε.mulRaw ⟨1, 2⟩) best payoff = true ↔ best.toRat - payoff.toRat ≤ ε.toRat / 2 := by
  unfold nearBest
  rw [Rational.le_iff_of_pos (Rational.subRaw_pos bestPos payoffPos) (Rational.mulRaw_pos epsPos (by decide)),
    Rational.subRaw_toRat bestPos payoffPos, Rational.mulRaw_toRat]
  have half : (⟨1, 2⟩ : Rational).toRat = 1 / 2 := by
    rw [Rational.toRat_eq_div]
    norm_num
  simp only [half, div_eq_mul_inv, one_mul]

/-- Keep the probabilities of near-best responses and add the remaining mass
to one best response. Only the probability receiving the mass needs reduction
to lowest terms. -/
def reallocateRow (ε : Rational) (scores probabilities : List Rational) : List Rational :=
  let actions := List.range scores.length
  let best := bestAction scores
  let bestPayoff := probabilityAt scores best
  let half := ε.mulRaw ⟨1, 2⟩
  let keep := fun a => nearBest half bestPayoff (probabilityAt scores a)
  let mass := sumRaw (actions.map fun a => if keep a then Rational.zero else probabilityAt probabilities a)
  actions.map fun a =>
    let kept := if keep a then probabilityAt probabilities a else Rational.zero
    if a == best then (kept.addRaw mass).normalize else kept

theorem reallocateRow_length (ε : Rational) (scores probabilities : List Rational) :
    (reallocateRow ε scores probabilities).length = scores.length := by
  simp [reallocateRow]

private theorem reallocateRow_at (ε : Rational) (scores probabilities : List Rational) (a : Nat)
    (epsPos : 0 < ε.denominator)
    (payoffs : ∀ j < scores.length, 0 < (probabilityAt scores j).denominator)
    (probs : ∀ q ∈ probabilities, Rational.probability q = true)
    (ha : a < scores.length) :
    (probabilityAt (reallocateRow ε scores probabilities) a).valid = true ∧
      (probabilityAt (reallocateRow ε scores probabilities) a).toRat =
        moveMass ε.toRat scores.length (fun j => (probabilityAt probabilities j).toRat)
          (fun j => (probabilityAt scores j).toRat) (bestAction scores) a := by
  let p := fun j => probabilityAt probabilities j
  let u := fun j => probabilityAt scores j
  let best := bestAction scores
  let keep := fun j => nearBest (ε.mulRaw ⟨1, 2⟩) (u best) (u j)
  let kept := if keep a then p a else Rational.zero
  let dropped := (List.range scores.length).map fun j => if keep j then Rational.zero else p j
  let mass := sumRaw dropped
  have read : probabilityAt (reallocateRow ε scores probabilities) a =
      if a == best then (kept.addRaw mass).normalize else kept := by
    unfold probabilityAt at *
    simp only [reallocateRow, List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some]
    rfl
  have bestIn : best < scores.length := (bestAction_spec scores (by omega) payoffs).1
  have keepIff (j : Nat) (hj : j < scores.length) :
      keep j = true ↔ (u best).toRat - (u j).toRat ≤ ε.toRat / 2 :=
    nearBest_spec epsPos (payoffs best bestIn) (payoffs j hj)
  have zeroValid : Rational.zero.valid = true := (Rational.valid_iff _).mpr (by decide)
  have pValid (j : Nat) : (p j).valid = true := by
    cases last : probabilities[j]? with
    | none => simpa only [p, probabilityAt, last, Option.getD_none] using zeroValid
    | some q =>
      simpa only [p, probabilityAt, last, Option.getD_some] using
        ((Rational.probability_iff _).mp (probs q (List.mem_of_getElem? last))).1
  have pPos (j : Nat) : 0 < (p j).denominator := ((Rational.valid_iff _).mp (pValid j)).1
  have keptValid : kept.valid = true := by
    unfold kept
    split
    · exact pValid a
    · exact zeroValid
  have keptEq : kept.toRat =
      keptWeight ε.toRat (fun j => (p j).toRat) (fun j => (u j).toRat) best a := by
    by_cases hk : keep a = true
    · simp [kept, keptWeight, hk, (keepIff a ha).mp hk]
    · have gap : ¬(u best).toRat - (u a).toRat ≤ ε.toRat / 2 := fun good => hk ((keepIff a ha).mpr good)
      simp [kept, keptWeight, hk, gap]
  obtain ⟨massPos, massEq⟩ := sumRaw_spec dropped (by
    intro q hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    split
    · decide
    · exact pPos j)
  have discardedEq : mass.toRat =
      discardedMass ε.toRat scores.length (fun j => (p j).toRat) (fun j => (u j).toRat) best := by
    unfold mass
    rw [massEq, discardedMass]
    unfold dropped
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have inRange := List.mem_range.mp hj
    by_cases hk : keep j = true
    · simp [discardedWeight, hk, (keepIff j inRange).mp hk]
    · have gap : ¬(u best).toRat - (u j).toRat ≤ ε.toRat / 2 :=
        fun good => hk ((keepIff j inRange).mpr good)
      simp [discardedWeight, hk, gap]
  change _ ∧ _ = moveMass ε.toRat scores.length (fun j => (p j).toRat) (fun j => (u j).toRat) best a
  rw [read]
  by_cases eq : a = best
  · simp only [beq_iff_eq, eq, ite_true, Rational.normalize_toRat]
    refine ⟨Rational.normalize_valid _, ?_⟩
    rw [Rational.addRaw_toRat ((Rational.valid_iff _).mp keptValid).1 massPos, keptEq, discardedEq]
    simp only [moveMass, eq, ite_true]
  · simp only [beq_iff_eq, eq, ite_false]
    exact ⟨keptValid, by simpa only [moveMass, eq, ite_false, add_zero] using keptEq⟩

/-- All pure-action payoffs of one player, computed against the supplied profile. -/
def actionScores (g : Game) (p : Profile) (i : Nat) : List Rational :=
  (List.range (g.actionCount i)).map (g.actionPayoffRaw p i)

theorem actionScores_length (g : Game) (p : Profile) (i : Nat) :
    (actionScores g p i).length = g.actionCount i := by
  simp [actionScores]

private theorem actionScores_at (g : Game) (p : Profile) (i a : Nat) (valid : g.valid = true)
    (mixed : checkMixedProfile g p = true) (ha : a < g.actionCount i) :
    0 < (probabilityAt (actionScores g p i) a).denominator ∧
      (probabilityAt (actionScores g p i) a).toRat = g.actionPayoff p.toRat i a := by
  simpa only [probabilityAt, actionScores, List.getElem?_map, List.getElem?_range ha, Option.map_some,
    Option.getD_some] using
      g.actionPayoffRaw_spec p i a valid ha (checkMixedProfile_probabilities g p mixed)

/-- Convert an approximate bimatrix equilibrium without changing the payoff matrices. -/
def convertProfile (ε : Rational) (g : Game) (p : Profile) : Profile :=
  (List.range g.actions.length).map fun i => reallocateRow ε (actionScores g p i) (p.row i)

theorem convertProfile_correct (g : Game) (e : Edge)
    (two : g.actions.length = 2) (edges : g.edges = [e]) (left : e.left = 0) (right : e.right = 1)
    (boundedLeft : ∀ a < g.actionCount 0, ∀ b < g.actionCount 1,
      0 ≤ (e.leftPayoff.entry a b).toRat ∧ (e.leftPayoff.entry a b).toRat ≤ 1)
    (boundedRight : ∀ a < g.actionCount 1, ∀ b < g.actionCount 0,
      0 ≤ (e.rightPayoff.entry a b).toRat ∧ (e.rightPayoff.entry a b).toRat ≤ 1)
    (ε : Rational) (epsPos : 0 < ε.denominator) (positive : 0 < ε.toRat) (p : Profile)
    (valid : g.valid = true) (mixed : checkMixedProfile g p = true)
    (approximate : g.ApproximateNash (ε.toRat ^ 2 / 8) p.toRat) :
    checkSupportedProfile ε g (convertProfile ε g p) = true := by
  let scores := actionScores g p
  let best := fun i => bestAction (scores i)
  let q := convertProfile ε g p
  have scoreLen (i : Nat) : (scores i).length = g.actionCount i := actionScores_length _ _ _
  have scoreSpec (i a : Nat) (ha : a < (scores i).length) :=
    actionScores_at g p i a valid mixed (scoreLen i ▸ ha)
  have size (i : Nat) (hi : i < g.actions.length) : 0 < (scores i).length := by
    rw [scoreLen]
    have h := (Bool.and_eq_true_iff.mp valid).1
    have atI := List.all_eq_true.mp h g.actions[i] (List.getElem_mem hi)
    simpa only [Game.actionCount, List.getElem?_eq_getElem hi, Option.getD_some, decide_eq_true_eq] using atI
  have inside (i : Nat) (hi : i < g.actions.length) : best i < g.actionCount i :=
    scoreLen i ▸ (bestAction_spec (scores i) (size i hi) (fun j hj => (scoreSpec i j hj).1)).1
  have maximal (i : Nat) (hi : i < g.actions.length) (a : Nat) (ha : a < g.actionCount i) :
      g.actionPayoff p.toRat i a ≤ g.actionPayoff p.toRat i (best i) := by
    have h := (bestAction_spec (scores i) (size i hi) (fun j hj => (scoreSpec i j hj).1)).2
      a ((scoreLen i).symm ▸ ha)
    rw [(scoreSpec i a ((scoreLen i).symm ▸ ha)).2,
      (scoreSpec i (best i) ((scoreLen i).symm ▸ inside i hi)).2] at h
    exact h
  obtain ⟨movedMixed, movedSupported⟩ :=
    convert_correct g e two edges left right boundedLeft boundedRight ε.toRat positive p.toRat best
      inside maximal (checkMixedProfile_sound _ _ mixed) approximate
  have row (i : Nat) (hi : i < g.actions.length) : q.row i = reallocateRow ε (scores i) (p.row i) := by
    simp only [q, convertProfile, Profile.row, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some, scores]
  have dims (i : Nat) (hi : i < g.actions.length) : (q.row i).length = g.actionCount i := by
    rw [row i hi, reallocateRow_length, scoreLen]
  have atAction (i : Nat) (hi : i < g.actions.length) (a : Nat) (ha : a < g.actionCount i) :
      (q.prob i a).valid = true ∧ q.toRat i a = convert g ε.toRat p.toRat best i a := by
    have spec := reallocateRow_at ε (scores i) (p.row i) a epsPos
      (fun j hj => (scoreSpec i j hj).1) (checkMixedProfile_probabilities g p mixed i)
      ((scoreLen i).symm ▸ ha)
    rw [← row i hi, scoreLen i] at spec
    refine ⟨spec.1, ?_⟩
    have eq (j : Nat) (hj : j < g.actionCount i) :=
      (scoreSpec i j ((scoreLen i).symm ▸ hj)).2
    have head := eq (best i) (inside i hi)
    have same (j : Nat) (hj : j < g.actionCount i) :
        (probabilityAt (scores i) (best i)).toRat - (probabilityAt (scores i) j).toRat =
          g.actionPayoff p.toRat i (best i) - g.actionPayoff p.toRat i j := by rw [head, eq j hj]
    have massEq : discardedMass ε.toRat (g.actionCount i) (p.toRat i)
        (fun j => (probabilityAt (scores i) j).toRat) (best i) =
        discardedMass ε.toRat (g.actionCount i) (p.toRat i) (g.actionPayoff p.toRat i) (best i) := by
      unfold discardedMass
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      simp only [discardedWeight, same j (List.mem_range.mp hj)]
    have value : q.toRat i a = moveMass ε.toRat (g.actionCount i) (p.toRat i)
        (fun j => (probabilityAt (scores i) j).toRat) (best i) a := spec.2
    rw [value, convert, moveMass, moveMass, keptWeight, keptWeight, same a ha, massEq]
  have agreement (i : Nat) (hi : i < g.actions.length) (a : Nat) (ha : a < g.actionCount i) :
      convert g ε.toRat p.toRat best i a = q.toRat i a :=
    (atAction i hi a ha).2.symm
  have qMixed := g.mixedProfile_of_agrees agreement movedMixed
  have checked := checkMixedProfile_complete g q (by simp [q, convertProfile]) dims (by
    intro i hi r hr
    obtain ⟨a, ha, eq⟩ := List.mem_iff_getElem.mp hr
    have inside := dims i hi ▸ ha
    have read : q.prob i a = r := by simp [Profile.prob, probabilityAt, List.getElem?_eq_getElem ha, eq]
    have bound := (qMixed i hi).2
    rw [← List.sum_toFinset (q.toRat i) List.nodup_range, List.toFinset_range] at bound
    have upper : q.toRat i a ≤ 1 := by
      rw [← bound]
      exact Finset.single_le_sum (fun j hj => (qMixed i hi).1 j (Finset.mem_range.mp hj))
        (Finset.mem_range.mpr inside)
    have lower := (qMixed i hi).1 a inside
    have reduced := (atAction i hi a inside).1
    rw [Profile.toRat, read] at lower upper
    rw [read] at reduced
    exact (Rational.probability_iff r).mpr ⟨reduced, lower, upper⟩) qMixed
  exact (checkSupportedProfile_iff ε g q valid epsPos).mpr
    ⟨checked, g.wellSupported_of_agrees valid agreement movedSupported⟩

end TFNP.Polymatrix.NashConversion
