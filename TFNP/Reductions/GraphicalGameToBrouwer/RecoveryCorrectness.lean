import TFNP.Reductions.GraphicalGameToBrouwer.Rounding
import TFNP.Reductions.GraphicalGameToBrouwer.Lipschitz
import TFNP.Problems.GraphicalGame.Semantics

/-! # Approximate Brouwer fixed points give well-supported equilibria -/

namespace TFNP.GraphicalGameToBrouwer

open GraphicalGame RationalCircuit ContinuousLocalOpt

private theorem snap_value (step : Nat) (stepPos : 0 < step) (q : Rational)
    (qPos : 0 < q.denominator) :
    (snap step q).toRat =
      if q.toRat ≤ 1 / (step : Rat) then 0
      else if 1 - 1 / (step : Rat) ≤ q.toRat then 1
      else q.toRat := by
  let a : Rational := ⟨1, step⟩
  let b : Rational := ⟨Int.ofNat (step - 1), step⟩
  have va : a.toRat = 1 / (step : Rat) := by rw [Rational.toRat_eq_div]; rfl
  have vb : b.toRat = 1 - 1 / (step : Rat) := by
    have nz : (step : Rat) ≠ 0 := by exact_mod_cast stepPos.ne'
    rw [Rational.toRat_eq_div]
    change (((step - 1 : Nat) : Int) : Rat) / (step : Rat) = _
    rw [Int.cast_natCast, Nat.cast_sub stepPos]
    push_cast
    field_simp
  unfold snap
  change (if q.le a then Rational.zero else if b.le q then Rational.one else q).toRat = _
  simp only [apply_ite Rational.toRat, Rational.toRat_zero, Rational.toRat_one,
    Rational.le_iff_of_pos qPos (show 0 < a.denominator from stepPos), Rational.le_iff_of_pos (show 0 < b.denominator from stepPos) qPos, va, vb]

private theorem zero_probability : Polymatrix.Rational.probability Rational.zero = true := by
  apply (Polymatrix.Rational.probability_iff _).mpr
  exact ⟨(Rational.valid_iff _).mpr ⟨by decide, by simp [Rational.zero]⟩, by
    simp [Rational.toRat_zero, Polymatrix.InUnit]⟩

private theorem one_probability : Polymatrix.Rational.probability Rational.one = true := by
  apply (Polymatrix.Rational.probability_iff _).mpr
  exact ⟨(Rational.valid_iff _).mpr ⟨by decide, by simp [Rational.one]⟩, by
    simp [Rational.toRat_one, Polymatrix.InUnit]⟩

private theorem snap_unit (step : Nat) (q : Rational)
    (valid : Polymatrix.Rational.probability q = true) :
    Polymatrix.Rational.probability (snap step q) = true := by
  unfold snap
  split
  · exact zero_probability
  · split
    · exact one_probability
    · exact valid

private theorem snap_distance {η q s : Rat} (eta : 0 ≤ η) (etaSmall : η < 1 / 2) (unit : Polymatrix.InUnit q)
    (snap : s = (if q ≤ η then 0 else if 1 - η ≤ q then 1 else q)) :
    |s - q| ≤ η ∧ (s < 1 → q < 1 - η) ∧ (0 < s → η < q) := by
  rcases unit with ⟨lower, upper⟩
  by_cases a : q ≤ η
  · rw [ite_eq_left a] at snap
    subst s
    rw [zero_sub, abs_neg, abs_of_nonneg lower]
    exact ⟨a, fun _ => by linarith [etaSmall], fun impossible => (lt_irrefl _ impossible).elim⟩
  · rw [ite_eq_right a] at snap
    by_cases b : 1 - η ≤ q
    · rw [ite_eq_left b] at snap
      subst s
      rw [abs_of_nonneg (sub_nonneg.mpr upper)]
      exact ⟨by linarith, fun impossible => (lt_irrefl _ impossible).elim, fun _ => lt_of_not_ge a⟩
    · rw [ite_eq_right b] at snap
      subst s
      rw [sub_self, abs_zero]
      exact ⟨eta, fun _ => lt_of_not_ge b, fun _ => lt_of_not_ge a⟩

private theorem residual_gap {η p zero one : Rat}
    (residual : |max 0 (min 1 (p + (one - zero))) - p| ≤ η) :
    (p < 1 - η → one - zero ≤ η) ∧ (η < p → zero - one ≤ η) := by
  constructor
  · intro inside
    by_contra! violation
    have update : p + η < max 0 (min 1 (p + (one - zero))) :=
      (lt_min (by linarith) (by linarith)).trans_le (le_max_right ..)
    linarith [(abs_le.mp residual).2]
  · intro inside
    by_contra! violation
    have update : max 0 (min 1 (p + (one - zero))) < p - η :=
      max_lt (by linarith) ((min_le_right ..).trans_lt (by linarith))
    linarith [(abs_le.mp residual).1]

private theorem precision_bound (ε : Rational) (g : Game)
    (den : 0 < ε.denominator) (pos : 0 < ε.toRat) :
    (2 * (g.players.length : Rat) + 1) * (1 / (precision ε g : Rat)) ≤ ε.toRat := by
  have realDen : (0 : Rat) < ε.denominator := by exact_mod_cast den
  have realStep : (0 : Rat) < precision ε g := by exact_mod_cast precision_pos ε g
  have numPos : 0 < ε.numerator := by
    rw [Rational.toRat_eq_div, div_pos_iff] at pos
    exact_mod_cast (pos.resolve_right (fun other => (not_lt_of_ge realDen.le) other.2)).1
  have numOne : (1 : Rat) ≤ (ε.numerator : Rat) := by exact_mod_cast numPos
  rw [Rational.toRat_eq_div, mul_one_div]
  apply (div_le_div_iff₀ realStep realDen).mpr
  have ample : (2 * (g.players.length : Rat) + 1) * ε.denominator ≤ (precision ε g : Rat) := by
    simp only [precision, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith [show (0 : Rat) ≤ (g.players.length : Rat) * ε.denominator by positivity]
  exact ample.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right numOne realStep.le)

private theorem bitCount_le (n : Nat) : Rational.bitCount n ≤ n := by
  rw [Rational.bitCount]
  split
  · omega
  · have ih := bitCount_le (n / 2)
    omega
termination_by n

private theorem sample_size (ε : Rational) (g : Game) (q : Rational)
    (valid : Polymatrix.Rational.probability q = true) (divides : q.denominator ∣ (instanceMap (ε, g)).mesh) :
    q.encodedLength ≤ answerCap ε g := by
  have spec := (Polymatrix.Rational.probability_iff q).mp valid
  have den := ((Rational.valid_iff q).mp spec.1).1
  have scaled : (0 : Rat) ≤ (q.numerator : Rat) ∧ (q.numerator : Rat) ≤ q.denominator := by
    rcases spec.2 with ⟨lower, upper⟩
    rw [Rational.toRat_eq_div] at lower upper
    have positive : (0 : Rat) < q.denominator := by exact_mod_cast den
    exact ⟨by
      have lo := (le_div_iff₀ positive).mp lower
      simpa only [zero_mul] using lo, by
      simpa only [one_mul] using (div_le_iff₀ positive).mp upper⟩
  have numeratorNonneg : 0 ≤ q.numerator := by exact_mod_cast scaled.1
  have abs_le : q.numerator.natAbs ≤ q.denominator := by
    have bound : q.numerator ≤ (q.denominator : Int) := by exact_mod_cast scaled.2
    exact Int.ofNat_le.mp (Int.natAbs_of_nonneg numeratorNonneg ▸ bound)
  have denMesh := Nat.le_of_dvd (mesh_pos ε g) divides
  have encoded : q.encodedLength ≤ 4 + 4 * (instanceMap (ε, g)).mesh := by
    unfold Rational.encodedLength
    have n := (bitCount_le _).trans (abs_le.trans denMesh)
    have d := (bitCount_le _).trans denMesh
    omega
  refine encoded.trans ?_
  have meshBound : (instanceMap (ε, g)).mesh ≤
      48 * (ε.denominator + 1) * (g.players.length + 1) * (g.players.length + 1) := by
    change (1 + 2 * g.players.length + 2) * precision ε g ≤ _
    calc
      _ ≤ (3 * (g.players.length + 1)) * precision ε g := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by unfold precision; ring
  let scale := (ε.denominator + 1) * (g.players.length + 1) * (g.players.length + 1)
  have scalePos : 0 < scale := by dsimp [scale]; positivity
  have meshWithScale : (instanceMap (ε, g)).mesh ≤ 48 * scale := by
    simpa only [scale, Nat.mul_assoc] using meshBound
  calc
    _ ≤ 4 + 4 * (48 * scale) := Nat.add_le_add_left (Nat.mul_le_mul_left _ meshWithScale) _
    _ ≤ 256 * scale := by omega
    _ = answerCap ε g := by unfold answerCap scale; ring

private theorem snapped_size (ε : Rational) (g : Game) (q : Rational)
    (valid : Polymatrix.Rational.probability q = true) (divides : q.denominator ∣ (instanceMap (ε, g)).mesh) :
    (snap (precision ε g) q).encodedLength ≤ answerCap ε g := by
  unfold snap
  split
  · exact sample_size ε g Rational.zero zero_probability (one_dvd _)
  · split
    · exact sample_size ε g Rational.one one_probability (one_dvd _)
    · exact sample_size ε g q valid divides

theorem recover_correct (ε : Rational) (den : 0 < ε.denominator) (pos : 0 < ε.toRat)
    (g : Game) (valid : g.valid = true) (answer : Brouwer.Answer)
    (accepted : Brouwer.IsSolution (instanceMap (ε, g)) answer) :
    check .wellSupported ε g (recover ⟨ε, g, answer⟩) = true := by
  cases answer with
  | invalidInstance =>
    simp [Brouwer.IsSolution, Brouwer.check, instanceMap_valid ε g valid] at accepted
  | lipschitzViolation left right axis =>
    simp only [Brouwer.IsSolution, Brouwer.check, Bool.and_eq_true, decide_eq_true_eq] at accepted
    rw [noViolation ε g valid left right axis accepted.1.1.2 accepted.1.2] at accepted
    exact False.elim (Bool.false_ne_true accepted.2)
  | approximate sample =>
    simp only [Brouwer.IsSolution, Brouwer.check, Bool.and_eq_true, decide_eq_true_eq] at accepted
    have stepPos := precision_pos ε g
    let η : Rat := 1 / (precision ε g : Rat)
    have etaPos : 0 < η := one_div_pos.mpr (by exact_mod_cast stepPos)
    have etaSmall : η < 1 / 2 := by
      have h : (2 : Rat) < precision ε g := by
        exact_mod_cast (show 2 < precision ε g by
          unfold precision
          have := Nat.mul_le_mul (Nat.le_add_left 1 ε.denominator) (Nat.le_add_left 1 g.players.length)
          nlinarith)
      change 1 / (precision ε g : Rat) < 1 / 2
      exact one_div_lt_one_div_of_lt (by norm_num) h
    obtain ⟨_, _, divides, _⟩ := sample.checked accepted.1.2
    let raw := sample.point
    let rounded := raw.map (snap (precision ε g))
    have rawMixed : mixed g raw = true := sample_mixed accepted.1.2
    have rawProb := (Bool.and_eq_true_iff.mp rawMixed).2
    have roundedMixed : mixed g rounded = true := by
      apply Bool.and_eq_true_iff.mpr
      refine ⟨beq_iff_eq.mpr (by rw [List.length_map, mixed_width rawMixed]), ?_⟩
      apply List.all_eq_true.mpr
      intro q member
      obtain ⟨before, present, rfl⟩ := List.mem_map.mp member
      exact snap_unit _ _ (List.all_eq_true.mp rawProb _ present)
    have budget : rounded.all (fun q => q.encodedLength ≤ answerCap ε g) = true := by
      apply List.all_eq_true.mpr
      intro q member
      obtain ⟨before, present, rfl⟩ := List.mem_map.mp member
      exact decide_eq_true (snapped_size ε g before (List.all_eq_true.mp rawProb _ present) (divides _ present))
    have roundedValue (i : Nat) (hi : i < g.players.length) :
        probabilityAt rounded i = snap (precision ε g) (probabilityAt raw i) := by
      have inside : i < raw.length := by rwa [mixed_width rawMixed]
      simp only [probabilityAt, Polymatrix.probabilityAt, rounded, List.getElem?_map, List.getElem?_eq_getElem inside,
        Option.map_some, Option.getD_some]
    let p := fun i => (probabilityAt raw i).toRat
    let s := fun i => (probabilityAt rounded i).toRat
    have close (i : Nat) (hi : i < g.players.length) :
        |s i - p i| ≤ η ∧ (s i < 1 → p i < 1 - η) ∧ (0 < s i → η < p i) := by
      have unit := probabilityAt_unit rawProb i
      apply snap_distance etaPos.le etaSmall unit.2
      change (probabilityAt rounded i).toRat = _
      rw [roundedValue i hi, snap_value _ stepPos _ unit.1]
    have approx := (Brouwer.approximate_iff _ _ accepted.1.2 stepPos).mp accepted.2
    change check .wellSupported ε g rounded = true
    apply (check_iff den valid).mpr
    refine ⟨⟨roundedMixed, budget⟩, fun i hi => ?_⟩
    have inputBound : i < (instanceMap (ε, g)).circuit.inputs.length := by
      change i < (updateCircuit g).inputs.length
      rwa [updateCircuit_inputs]
    have residual := approx i inputBound
    change |(onOutput (updateCircuit g) ((updateCircuit g).evaluate raw) i).toRat - p i| ≤ _ at residual
    rw [epsilon_value, updateCircuit_value g valid raw rawMixed i hi] at residual
    have gap := residual_gap residual
    have zero := abs_le.mp (payoff_difference g valid rounded raw roundedMixed rawMixed etaPos.le
      (fun j hj => (close j hj).1) i hi false)
    have one := abs_le.mp (payoff_difference g valid rounded raw roundedMixed rawMixed etaPos.le
      (fun j hj => (close j hj).1) i hi true)
    have error : (2 * (g.players.length : Rat) + 1) * η ≤ ε.toRat := precision_bound ε g den pos
    change (0 < s i → g.players[i].value s false - g.players[i].value s true ≤ ε.toRat) ∧
      (s i < 1 → g.players[i].value s true - g.players[i].value s false ≤ ε.toRat)
    change -((g.players.length : Rat) * η) ≤ g.players[i].value s false - g.players[i].value p false ∧ _ at zero
    change -((g.players.length : Rat) * η) ≤ g.players[i].value s true - g.players[i].value p true ∧ _ at one
    constructor
    · intro supported
      have near := gap.2 ((close i hi).2.2 supported)
      linarith [zero.2, one.1]
    · intro supported
      have near := gap.1 ((close i hi).2.1 supported)
      linarith [zero.1, one.2]

end TFNP.GraphicalGameToBrouwer
