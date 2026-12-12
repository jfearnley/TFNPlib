import TFNP.Data.Polymatrix.Profiles
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Support-preserving rounding of a probability row

Round probabilities down to multiples of the reciprocal grid size.
Give the remaining ticks to the first action with positive probability.
The output has the same length, total mass one, and no new actions in
support. Each probability changes by at most the row length divided by
the grid size.
-/

namespace TFNP.Polymatrix.GridRounding

open scoped BigOperators

def floorTicks (grid : Nat) (q : Rational) : Nat :=
  grid * q.numerator.natAbs / q.denominator

def roundTicks (grid extra : Nat) : List Rational → List Nat
  | [] => []
  | q :: qs =>
    if q.numerator = 0 then
      0 :: roundTicks grid extra qs
    else
      (floorTicks grid q + extra) :: qs.map (floorTicks grid)

def gridProbability (grid ticks : Nat) : Rational :=
  (⟨Int.ofNat ticks, grid⟩ : Rational).normalize

def roundRow (grid : Nat) (row : List Rational) : List Rational :=
  let remainder := grid - (row.map (floorTicks grid)).sum
  (roundTicks grid remainder row).map (gridProbability grid)

@[simp] theorem roundTicks_length (grid extra : Nat) (row : List Rational) :
    (roundTicks grid extra row).length = row.length := by
  induction row with
  | nil => rfl
  | cons q row ih =>
    by_cases h : q.numerator = 0 <;> simp [roundTicks, h, ih]

@[simp] theorem roundRow_length (grid : Nat) (row : List Rational) :
    (roundRow grid row).length = row.length := by
  simp only [roundRow, List.length_map, roundTicks_length]

private theorem floor_zero (grid : Nat) {q : Rational} (zero : q.numerator = 0) :
    floorTicks grid q = 0 := by
  simp [floorTicks, zero]

private theorem roundTicks_sum (grid extra : Nat) (row : List Rational)
    (supported : ∃ q ∈ row, q.numerator ≠ 0) :
    (roundTicks grid extra row).sum = (row.map (floorTicks grid)).sum + extra := by
  induction row with
  | nil => simp at supported
  | cons q row ih =>
    by_cases zero : q.numerator = 0
    · have tail : ∃ q ∈ row, q.numerator ≠ 0 := by
        obtain ⟨p, hp, nz⟩ := supported
        rcases List.mem_cons.mp hp with rfl | member
        · exact (nz zero).elim
        · exact ⟨p, member, nz⟩
      simp [roundTicks, zero, floor_zero grid zero, ih tail]
    · simp [roundTicks, zero, Nat.add_right_comm]

private theorem roundTicks_at (grid extra : Nat) (row : List Rational)
    (i : Nat) (hi : i < row.length) :
    let ticks := roundTicks grid extra row
    let q := row[i]
    let r := ticks[i]'(by rwa [roundTicks_length])
    floorTicks grid q ≤ r ∧ r ≤ floorTicks grid q + extra ∧ (q.numerator = 0 → r = 0) := by
  induction row generalizing i with
  | nil => simp at hi
  | cons q row ih =>
    cases i with
    | zero =>
      by_cases zero : q.numerator = 0
      · simp [roundTicks, zero, floor_zero grid zero]
      · simp [roundTicks, zero]
    | succ i =>
      have inside : i < row.length := Nat.lt_of_succ_lt_succ hi
      by_cases zero : q.numerator = 0
      · simpa only [roundTicks, ite_eq_left zero, List.getElem_cons_succ] using ih i inside
      · simp only [roundTicks, ite_eq_right zero, List.getElem_cons_succ, List.getElem_map]
        exact ⟨le_rfl, Nat.le_add_right .., floor_zero grid⟩

private theorem floorTicks_bounds (grid : Nat) {q : Rational} (den : 0 < q.denominator)
    (nonnegative : 0 ≤ q.toRat) :
    (floorTicks grid q : Rat) ≤ (grid : Rat) * q.toRat ∧
      (grid : Rat) * q.toRat ≤ (floorTicks grid q : Rat) + 1 := by
  have dPos : (0 : Rat) < q.denominator := by exact_mod_cast den
  have num : 0 ≤ q.numerator := by
    rw [Rational.toRat_eq_div] at nonnegative
    have h := (le_div_iff₀ dPos).mp nonnegative
    exact_mod_cast (show (0 : Rat) ≤ (q.numerator : Rat) by simpa only [zero_mul] using h)
  have abs : (q.numerator.natAbs : Rat) = (q.numerator : Rat) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : Int => (z : Rat)) (Int.natAbs_of_nonneg num)
  have low := Nat.div_mul_le_self (grid * q.numerator.natAbs) q.denominator
  have high := (Nat.lt_div_mul_add (a := grid * q.numerator.natAbs) den).le
  simp only [Rational.toRat_eq_div, ← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ dPos).mpr
    have bound : (floorTicks grid q : Rat) * (q.denominator : Rat) ≤
        (grid : Rat) * (q.numerator.natAbs : Rat) := by
      exact_mod_cast low
    rwa [abs] at bound
  · apply (div_le_iff₀ dPos).mpr
    have bound : (grid : Rat) * (q.numerator.natAbs : Rat) ≤
        (floorTicks grid q : Rat) * (q.denominator : Rat) + (q.denominator : Rat) := by
      exact_mod_cast high
    rw [abs] at bound
    linarith only [bound]

private theorem remainder_le (grid : Nat) (row : List Rational)
    (positive : ∀ q ∈ row, 0 < q.denominator ∧ 0 ≤ q.toRat)
    (mass : (row.map Rational.toRat).sum = 1) :
    (row.map (floorTicks grid)).sum ≤ grid ∧ grid - (row.map (floorTicks grid)).sum ≤ row.length := by
  let reals := row.map Rational.toRat
  let floors := row.map (floorTicks grid)
  have floorSum : (floors.sum : Rat) = (row.map fun q => (floorTicks grid q : Rat)).sum := by
    simp only [floors, Nat.cast_list_sum, List.map_map, Function.comp_def]
  have scaledMass : (row.map fun q => (grid : Rat) * q.toRat).sum = grid := by
    rw [show row.map (fun q => (grid : Rat) * q.toRat) = reals.map ((grid : Rat) * ·) by
      simp only [reals, List.map_map, Function.comp_def]]
    rw [List.sum_map_mul_left]
    change (grid : Rat) * (reals.map id).sum = grid
    rw [List.map_id]
    change (grid : Rat) * (row.map Rational.toRat).sum = grid
    rw [mass, mul_one]
  have lower : (floors.sum : Rat) ≤ grid := by
    rw [floorSum, ← scaledMass]
    exact List.sum_le_sum fun q hq => (floorTicks_bounds grid (positive q hq).1 (positive q hq).2).1
  have upper : (grid : Rat) ≤ (floors.sum : Rat) + row.length := by
    rw [floorSum]
    calc
      _ = (row.map fun q => (grid : Rat) * q.toRat).sum := scaledMass.symm
      _ ≤ (row.map fun q => (floorTicks grid q : Rat) + 1).sum :=
        List.sum_le_sum fun q hq => (floorTicks_bounds grid (positive q hq).1 (positive q hq).2).2
      _ = _ := by
        rw [List.sum_map_add]
        simp
  have lowerNat : floors.sum ≤ grid := by exact_mod_cast lower
  have upperNat : grid ≤ floors.sum + row.length := by exact_mod_cast upper
  change floors.sum ≤ grid ∧ grid - floors.sum ≤ row.length
  exact ⟨lowerNat, by omega⟩

private theorem nonzero_of_mass (row : List Rational) (mass : (row.map Rational.toRat).sum = 1) :
    ∃ q ∈ row, q.numerator ≠ 0 := by
  by_contra! absent
  have allZero : row.map Rational.toRat = row.map (fun _ => (0 : Rat)) := by
    apply List.map_congr_left
    intro q hq
    rw [Rational.toRat_eq_div, absent q hq, Int.cast_zero, zero_div]
  simp [allZero] at mass

theorem gridProbability_toRat (grid ticks : Nat) :
    (gridProbability grid ticks).toRat = (ticks : Rat) / grid := by
  rw [gridProbability, Rational.normalize_toRat, Rational.toRat_eq_div]
  change (((ticks : Int) : Rat) / (grid : Rat)) = _
  rw [Int.cast_natCast]

/-- Rounding a distribution gives canonical probabilities adding to one,
and each coordinate stays within the grid error without introducing new support. -/
theorem roundRow_spec (grid : Nat) (gridPos : 0 < grid) (row : List Rational)
    (positive : ∀ q ∈ row, 0 < q.denominator ∧ 0 ≤ q.toRat)
    (mass : (row.map Rational.toRat).sum = 1) :
    let out := roundRow grid row
    (∀ q ∈ out, Rational.probability q = true) ∧ (out.map Rational.toRat).sum = 1 ∧
      ∀ i (hi : i < row.length),
        let old := row[i]
        let fresh := out[i]'(by rwa [roundRow_length])
        |fresh.toRat - old.toRat| ≤ (row.length : Rat) / grid ∧
          (old.toRat = 0 → fresh.toRat = 0) := by
  let extra := grid - (row.map (floorTicks grid)).sum
  let ticks := roundTicks grid extra row
  let scaled := ticks.map (gridProbability grid)
  have dPos : (0 : Rat) < grid := by exact_mod_cast gridPos
  obtain ⟨floorSum, extra_le⟩ := remainder_le grid row positive mass
  have total : ticks.sum = grid := by
    dsimp only [ticks]
    rw [roundTicks_sum _ _ _ (nonzero_of_mass row mass)]
    exact Nat.add_sub_of_le floorSum
  have normed : (scaled.map Rational.toRat).sum = 1 := by
    simp only [scaled, List.map_map, Function.comp_def, gridProbability_toRat, div_eq_mul_inv]
    have mapEq : ticks.map (fun q : Nat => (q : Rat) * (grid : Rat)⁻¹) =
        (ticks.map (fun q : Nat => (q : Rat))).map (· * (grid : Rat)⁻¹) := by
      simp only [List.map_map, Function.comp_def]
    rw [mapEq, List.sum_map_mul_right]
    change ((ticks.map (fun q : Nat => (q : Rat))).map id).sum * (grid : Rat)⁻¹ = 1
    rw [List.map_id, ← Nat.cast_list_sum, total]
    exact mul_inv_cancel₀ dPos.ne'
  refine ⟨?_, normed, ?_⟩
  · change ∀ q ∈ scaled, Rational.probability q = true
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    have bound := (List.single_le_sum (fun x _ => Nat.zero_le x) _ hr).trans_eq total
    apply (Rational.probability_iff _).mpr
    refine ⟨Rational.normalize_valid _, ?_⟩
    rw [gridProbability_toRat]
    have rBound : (r : Rat) ≤ grid := by exact_mod_cast bound
    exact ⟨div_nonneg (Nat.cast_nonneg r) dPos.le,
      (div_le_iff₀ dPos).mpr (by simpa only [one_mul] using rBound)⟩
  · intro i hi
    have h := roundTicks_at grid extra row i hi
    have tickInside : i < ticks.length := by simpa only [ticks, roundTicks_length] using hi
    let old := row[i]
    let fresh := ticks[i]
    have good := positive old (List.getElem_mem hi)
    have floor := floorTicks_bounds grid good.1 good.2
    have low : (floorTicks grid old : Rat) ≤ fresh := by exact_mod_cast h.1
    have high : (fresh : Rat) ≤ (floorTicks grid old : Rat) + extra := by exact_mod_cast h.2.1
    change |(scaled[i]'(by simpa only [scaled, List.length_map] using tickInside)).toRat - old.toRat| ≤ _ ∧ _
    simp only [scaled, List.getElem_map, gridProbability_toRat]
    have width : (1 : Rat) ≤ row.length := by exact_mod_cast (show 1 ≤ row.length by omega)
    have extraRat : (extra : Rat) ≤ row.length := by exact_mod_cast extra_le
    constructor
    · have value : (grid : Rat) * ((fresh : Rat) / grid - old.toRat) =
          (fresh : Rat) - (grid : Rat) * old.toRat := by field_simp
      apply (le_div_iff₀ dPos).mpr
      calc
        _ = |(grid : Rat) * ((fresh : Rat) / grid - old.toRat)| := by
          rw [abs_mul, abs_of_pos dPos, mul_comm]
        _ = |(fresh : Rat) - (grid : Rat) * old.toRat| := congrArg abs value
        _ ≤ _ := abs_le.mpr ⟨by linarith only [floor.2, low, width],
          by linarith only [floor.1, high, extraRat]⟩
    · intro absent
      have num : old.numerator = 0 := by
        rw [Rational.toRat_eq_div, div_eq_zero_iff] at absent
        have den : (old.denominator : Rat) ≠ 0 := by exact_mod_cast good.1.ne'
        exact_mod_cast (absent.resolve_right den)
      have roundedZero : fresh = 0 := h.2.2 num
      change (scaled[i]'(by simpa only [scaled, List.length_map] using tickInside)).toRat = 0
      simp only [scaled, List.getElem_map, gridProbability_toRat]
      change (fresh : Rat) / grid = 0
      rw [roundedZero, Nat.cast_zero, zero_div]

end TFNP.Polymatrix.GridRounding
