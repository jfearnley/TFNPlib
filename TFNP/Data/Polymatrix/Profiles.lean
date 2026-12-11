import TFNP.Data.Polymatrix
import TFNP.Data.Polymatrix.Probability
import TFNP.Data.RationalArithmetic

/-!
# Exact payoff computation for finite polymatrix games

A profile stores one rational probability for each action of each player.
The executable payoff sums use positive-denominator rational arithmetic.
-/

namespace TFNP.Polymatrix

abbrev Profile := List (List Rational)

def Profile.row (p : Profile) (i : Nat) : List Rational := p[i]?.getD []

def Profile.prob (p : Profile) (i a : Nat) : Rational := probabilityAt (p.row i) a

def Profile.toRat (p : Profile) (i a : Nat) : Rat := (p.prob i a).toRat

private def denominatorProduct : List Rational → Nat
  | [] => 1
  | v :: vs => max 1 v.denominator * denominatorProduct vs

private def weightedNumerator (common : Nat) : List Rational → Int
  | [] => 0
  | v :: vs => v.numerator * Int.ofNat (common / max 1 v.denominator) + weightedNumerator common vs

/-- Sum positive-denominator rationals using a common denominator. -/
def sumRaw (vs : List Rational) : Rational :=
  let common := denominatorProduct vs
  ⟨weightedNumerator common vs, common⟩

private theorem denominatorProduct_pos (vs : List Rational) : 0 < denominatorProduct vs := by
  induction vs with
  | nil => decide
  | cons v vs ih => exact Nat.mul_pos (Nat.zero_lt_succ 0 |>.trans_le (le_max_left ..)) ih

private theorem denominator_dvd (vs : List Rational) (v : Rational) (hv : v ∈ vs) :
    max 1 v.denominator ∣ denominatorProduct vs := by
  induction vs with
  | nil => simp at hv
  | cons head tail ih =>
    rcases List.mem_cons.mp hv with rfl | member
    · exact dvd_mul_right ..
    · exact (ih member).trans (dvd_mul_left ..)

private theorem weightedNumerator_spec (common : Nat) (vs : List Rational) (commonPos : 0 < common)
    (positive : ∀ v ∈ vs, 0 < v.denominator) (divides : ∀ v ∈ vs, max 1 v.denominator ∣ common) :
    (weightedNumerator common vs : Rat) / (common : Rat) = (vs.map Rational.toRat).sum := by
  induction vs with
  | nil => simp [weightedNumerator]
  | cons v vs ih =>
    have h := positive v (List.mem_cons_self ..)
    have head := divides v (List.mem_cons_self ..)
    have tail := ih (fun q h => positive q (List.mem_cons_of_mem _ h)) (fun q h => divides q (List.mem_cons_of_mem _ h))
    have useDenominator : max 1 v.denominator = v.denominator := max_eq_right (by omega)
    rw [useDenominator] at head
    have factor : ((common / v.denominator : Nat) : Rat) * (v.denominator : Rat) = (common : Rat) := by
      exact_mod_cast Nat.div_mul_cancel head
    have commonNonzero : (common : Rat) ≠ 0 := by exact_mod_cast commonPos.ne'
    have denNonzero : (v.denominator : Rat) ≠ 0 := by exact_mod_cast h.ne'
    simp only [weightedNumerator, useDenominator, Int.cast_add, Int.cast_mul, add_div, tail,
      List.map_cons, List.sum_cons]
    congr 1
    rw [Rational.toRat_eq_div, div_eq_div_iff commonNonzero denNonzero]
    have castFactor : (Int.ofNat (common / v.denominator) : Rat) = ((common / v.denominator : Nat) : Rat) :=
      Int.cast_natCast _
    rw [castFactor, mul_assoc, factor]

theorem sumRaw_spec (vs : List Rational) (positive : ∀ v ∈ vs, 0 < v.denominator) :
    0 < (sumRaw vs).denominator ∧ (sumRaw vs).toRat = (vs.map Rational.toRat).sum := by
  have h := denominatorProduct_pos vs
  exact ⟨h, (Rational.toRat_eq_div (sumRaw vs)).trans
    (weightedNumerator_spec _ vs h positive (denominator_dvd vs))⟩

private def PayoffMatrix.expectedRaw (m : PayoffMatrix) (own neighbors : Nat) (p : List Rational) : Rational :=
  sumRaw ((List.range neighbors).map fun b => (probabilityAt p b).mulRaw (m.entry own b))

private theorem entry_positive (m : PayoffMatrix) {own neighbors a b : Nat} (valid : m.valid own neighbors = true)
    (ha : a < own) (hb : b < neighbors) : 0 < (m.entry a b).denominator := by
  simp only [PayoffMatrix.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at valid
  have rowBound : a < m.length := valid.1.symm ▸ ha
  have row := valid.2 m[a] (List.getElem_mem rowBound)
  have columnBound : b < m[a].length := row.1.symm ▸ hb
  have value := row.2 m[a][b] (List.getElem_mem columnBound)
  simpa only [PayoffMatrix.entry, List.getElem?_eq_getElem rowBound, List.getElem?_eq_getElem columnBound,
    Option.getD_some] using ((TFNP.Rational.valid_iff _).mp value).1

private theorem expectedRaw_spec (m : PayoffMatrix) (own neighbors a : Nat) (p : List Rational)
    (valid : m.valid own neighbors = true) (ha : a < own)
    (probabilities : ∀ q ∈ p, Rational.probability q = true) :
    0 < (m.expectedRaw a neighbors p).denominator ∧
      (m.expectedRaw a neighbors p).toRat = m.expected a neighbors (fun b => (probabilityAt p b).toRat) := by
  have sum := sumRaw_spec ((List.range neighbors).map fun b => (probabilityAt p b).mulRaw (m.entry a b)) (by
    intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    exact Rational.mulRaw_pos (probabilityAt_unit p probabilities b).1
      (entry_positive m valid ha (List.mem_range.mp hb)))
  simpa only [PayoffMatrix.expectedRaw, PayoffMatrix.expected, List.map_map, Function.comp_def,
    Rational.mulRaw_toRat] using sum

private def Edge.actionPayoffRaw (e : Edge) (g : Game) (p : Profile) (i a : Nat) : Rational :=
  if i == e.left then e.leftPayoff.expectedRaw a (g.actionCount e.right) (p.row e.right)
  else if i == e.right then e.rightPayoff.expectedRaw a (g.actionCount e.left) (p.row e.left)
  else Rational.zero

private theorem Edge.actionPayoffRaw_spec (e : Edge) (g : Game) (p : Profile) (i a : Nat)
    (valid : e.valid g = true) (ha : a < g.actionCount i)
    (probabilities : ∀ j, ∀ q ∈ p.row j, Rational.probability q = true) :
    0 < (e.actionPayoffRaw g p i a).denominator ∧ (e.actionPayoffRaw g p i a).toRat = e.actionPayoff g p.toRat i a := by
  simp only [Edge.valid, Bool.and_eq_true] at valid
  simp only [Edge.actionPayoffRaw, Edge.actionPayoff, beq_iff_eq]
  split
  · rename_i hl
    subst i
    exact expectedRaw_spec _ _ _ a (p.row e.right) valid.1.2 ha (probabilities e.right)
  · split
    · rename_i hr
      subst i
      exact expectedRaw_spec _ _ _ a (p.row e.left) valid.2 ha (probabilities e.left)
    · exact ⟨by decide, rfl⟩

def Game.actionPayoffRaw (g : Game) (p : Profile) (i a : Nat) : Rational :=
  sumRaw (g.edges.map fun e => e.actionPayoffRaw g p i a)

theorem Game.actionPayoffRaw_spec (g : Game) (p : Profile) (i a : Nat) (valid : g.valid = true)
    (ha : a < g.actionCount i) (probabilities : ∀ j, ∀ q ∈ p.row j, Rational.probability q = true) :
    0 < (g.actionPayoffRaw p i a).denominator ∧ (g.actionPayoffRaw p i a).toRat = g.actionPayoff p.toRat i a := by
  simp only [Game.valid, Bool.and_eq_true, List.all_eq_true] at valid
  have parts (e : Edge) (he : e ∈ g.edges) := e.actionPayoffRaw_spec g p i a (valid.2 e he) ha probabilities
  have sum := sumRaw_spec (g.edges.map fun e => e.actionPayoffRaw g p i a) (by
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact (parts e he).1)
  refine ⟨sum.1, ?_⟩
  rw [Game.actionPayoffRaw, sum.2, Game.actionPayoff, List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun e he => (parts e he).2))

private def checkRow (actions : Nat) (row : List Rational) : Bool :=
  let mass := sumRaw row
  row.length == actions && row.all Rational.probability && mass.numerator == Int.ofNat mass.denominator

def checkMixedProfile (g : Game) (p : Profile) : Bool :=
  p.length == g.actions.length &&
    (List.range g.actions.length).all (fun i => checkRow (g.actionCount i) (p.row i))

private theorem checkMixedProfile_data (g : Game) (p : Profile) (checked : checkMixedProfile g p = true) :
    p.length = g.actions.length ∧ ∀ i < g.actions.length,
      (p.row i).length = g.actionCount i ∧
      (∀ q ∈ p.row i, Rational.probability q = true) ∧
      (sumRaw (p.row i)).numerator = Int.ofNat (sumRaw (p.row i)).denominator := by
  simp only [checkMixedProfile, checkRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at checked
  exact ⟨checked.1, fun i hi => ⟨(checked.2 i hi).1.1, (checked.2 i hi).1.2, (checked.2 i hi).2⟩⟩

theorem checkMixedProfile_dimensions (g : Game) (p : Profile) (checked : checkMixedProfile g p = true) :
    p.length = g.actions.length ∧ ∀ i (hi : i < p.length), p[i].length = g.actionCount i := by
  obtain ⟨length, rows⟩ := checkMixedProfile_data g p checked
  refine ⟨length, fun i hi => ?_⟩
  simpa only [Profile.row, List.getElem?_eq_getElem hi, Option.getD_some] using (rows i (length ▸ hi)).1

theorem checkMixedProfile_probabilities (g : Game) (p : Profile) (checked : checkMixedProfile g p = true) :
    ∀ i, ∀ q ∈ p.row i, Rational.probability q = true := by
  obtain ⟨width, rows⟩ := checkMixedProfile_data g p checked
  intro i q hq
  by_cases hi : i < g.actions.length
  · exact (rows i hi).2.1 q hq
  · rw [Profile.row, List.getElem?_eq_none (by omega), Option.getD_none] at hq
    exact False.elim (List.not_mem_nil hq)

private theorem rowValues (g : Game) (p : Profile) (i : Nat) (width : (p.row i).length = g.actionCount i) :
    (List.range (g.actionCount i)).map (p.toRat i) = (p.row i).map Rational.toRat := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, width]
  · intro j _ hj
    have inside : j < (p.row i).length := by simpa only [List.length_map] using hj
    simp only [List.getElem_map, List.getElem_range, Profile.toRat, Profile.prob, probabilityAt,
      List.getElem?_eq_getElem inside, Option.getD_some]

theorem checkMixedProfile_sound (g : Game) (p : Profile) (checked : checkMixedProfile g p = true) :
    g.MixedProfile p.toRat := by
  intro i hi
  obtain ⟨width, probs, numerator⟩ := (checkMixedProfile_data g p checked).2 i hi
  have spec := sumRaw_spec (p.row i) (fun q hq => ((TFNP.Rational.valid_iff _).mp
    ((Rational.probability_iff _).mp (probs q hq)).1).1)
  refine ⟨fun a _ => (probabilityAt_unit _ probs a).2.1, ?_⟩
  have mass : (sumRaw (p.row i)).toRat = 1 := by
    change mkRat _ _ = mkRat 1 1
    rw [Rat.mkRat_eq_iff spec.1.ne' (by decide)]
    simpa using numerator
  rw [rowValues g p i width, ← spec.2]
  exact mass

theorem checkMixedProfile_complete (g : Game) (p : Profile) (width : p.length = g.actions.length)
    (dimensions : ∀ i < g.actions.length, (p.row i).length = g.actionCount i)
    (probabilities : ∀ i < g.actions.length, ∀ q ∈ p.row i, Rational.probability q = true)
    (mixed : g.MixedProfile p.toRat) : checkMixedProfile g p = true := by
  simp only [checkMixedProfile, checkRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨width, fun i hi => ⟨⟨dimensions i hi, probabilities i hi⟩, ?_⟩⟩
  have spec := sumRaw_spec (p.row i) (fun q hq => ((TFNP.Rational.valid_iff _).mp
    ((Rational.probability_iff _).mp (probabilities i hi q hq)).1).1)
  have mass := (mixed i hi).2
  rw [rowValues g p i (dimensions i hi), ← spec.2] at mass
  change mkRat _ _ = mkRat 1 1 at mass
  rw [Rat.mkRat_eq_iff spec.1.ne' (by decide)] at mass
  simpa using mass

private def checkPlayer (ε : Rational) (g : Game) (p : Profile) (i : Nat) : Bool :=
  let actions := List.range (g.actionCount i)
  let scores := actions.map (g.actionPayoffRaw p i)
  actions.all fun a =>
    (p.prob i a).numerator == 0 ||
      let earned := scores[a]?.getD Rational.zero
      scores.all (fun other => (other.subRaw earned).le ε)

def checkSupportedProfile (ε : Rational) (g : Game) (p : Profile) : Bool :=
  checkMixedProfile g p && (List.range g.actions.length).all (checkPlayer ε g p)

private theorem supported_iff (ε : Rational) (g : Game) (p : Profile) (i : Nat)
    (valid : g.valid = true) (den : 0 < ε.denominator)
    (pure : ∀ j, ∀ q ∈ p.row j, Rational.probability q = true) :
    checkPlayer ε g p i = true ↔
      ∀ a < g.actionCount i, ∀ b < g.actionCount i,
        0 < p.toRat i a → g.actionPayoff p.toRat i b - g.actionPayoff p.toRat i a ≤ ε.toRat := by
  have admissible (a : Nat) : 0 < (p.prob i a).denominator ∧ InUnit (p.toRat i a) :=
    probabilityAt_unit (p.row i) (pure i) a
  have active (a : Nat) : (p.prob i a).numerator ≠ 0 ↔ 0 < p.toRat i a := by
    have zero : p.toRat i a = 0 ↔ (p.prob i a).numerator = 0 := Rat.mkRat_eq_zero (admissible a).1.ne'
    exact ⟨fun nonzero => lt_of_le_of_ne (admissible a).2.1 (fun h => nonzero (zero.mp h.symm)),
      fun positive h => positive.ne' (zero.mpr h)⟩
  simp only [checkPlayer, List.all_eq_true, List.mem_range]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  have value : ((List.range (g.actionCount i)).map (g.actionPayoffRaw p i))[a]?.getD Rational.zero =
      g.actionPayoffRaw p i a := by
    simp only [List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some]
  rw [value, Bool.or_eq_true, beq_iff_eq]
  by_cases x : (p.prob i a).numerator = 0
  · have noSupport : ¬ 0 < p.toRat i a := fun positive => (active a).mpr positive x
    simp [x, noSupport]
  simp only [x, false_or]
  have yesSupport := (active a).mp x
  simp only [List.all_eq_true, List.mem_map, List.mem_range, yesSupport, true_implies]
  have aSpec := g.actionPayoffRaw_spec p i a valid ha pure
  constructor
  · intro tests b hb
    have bSpec := g.actionPayoffRaw_spec p i b valid hb pure
    have test := tests (g.actionPayoffRaw p i b) ⟨b, hb, rfl⟩
    rw [Rational.le_iff_of_pos (Rational.subRaw_pos bSpec.1 aSpec.1) den,
      Rational.subRaw_toRat bSpec.1 aSpec.1, aSpec.2, bSpec.2] at test
    exact test
  · intro rules other hother
    obtain ⟨b, hb, rfl⟩ := hother
    have bSpec := g.actionPayoffRaw_spec p i b valid hb pure
    rw [Rational.le_iff_of_pos (Rational.subRaw_pos bSpec.1 aSpec.1) den,
      Rational.subRaw_toRat bSpec.1 aSpec.1, aSpec.2, bSpec.2]
    exact rules b hb

theorem checkSupportedProfile_iff (ε : Rational) (g : Game) (p : Profile) (valid : g.valid = true)
    (den : 0 < ε.denominator) :
    checkSupportedProfile ε g p = true ↔ checkMixedProfile g p = true ∧ g.WellSupported ε.toRat p.toRat := by
  simp only [checkSupportedProfile, Bool.and_eq_true]
  apply and_congr_right
  intro checked
  have input := checkMixedProfile_probabilities g p checked
  simp only [List.all_eq_true, List.mem_range, Game.WellSupported]
  exact forall_congr' fun i => forall_congr' fun _ => supported_iff ε g p i valid den input

ptime_compile checkSupportedProfile

end TFNP.Polymatrix
