import TFNP.Data.Polymatrix.GridRounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Well-supported equilibria on a rational grid

Round each player's distribution independently. Support can only
shrink. A uniform bound on the payoffs and the coordinate errors
bounds the new deviation gains.
-/

namespace TFNP.Polymatrix.GridRounding

open scoped BigOperators

def roundProfile (grid : Nat) (p : Profile) : Profile :=
  p.map (roundRow grid)

@[simp] theorem roundProfile_row (grid : Nat) (p : Profile) (i : Nat) :
    (roundProfile grid p).row i = roundRow grid (p.row i) := by
  simp only [roundProfile, Profile.row, List.getElem?_map]
  cases p[i]? <;> rfl

private theorem values_of_row (row : List Rational) :
    ((List.range row.length).map fun j => (probabilityAt row j).toRat) = row.map Rational.toRat := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro j _ hj
    have inside : j < row.length := by simpa only [List.length_map] using hj
    simp only [List.getElem_map, List.getElem_range, probabilityAt, List.getElem?_eq_getElem inside, Option.getD_some]

/-- Rounding preserves the mixed-profile check, with an explicit error
bound and support implication on every in-bounds action. -/
theorem roundProfile_mixed (g : Game) (grid : Nat) (gridPos : 0 < grid) (p : Profile)
    (checked : checkMixedProfile g p = true) :
    let out := roundProfile grid p
    checkMixedProfile g out = true ∧ ∀ i < g.actions.length, ∀ j < g.actionCount i,
      |out.toRat i j - p.toRat i j| ≤ (g.actionCount i : Rat) / grid ∧
        (p.toRat i j = 0 → out.toRat i j = 0) := by
  let out := roundProfile grid p
  obtain ⟨width, sizes⟩ := checkMixedProfile_dimensions g p checked
  have probabilities := checkMixedProfile_probabilities g p checked
  have distribution := checkMixedProfile_sound g p checked
  have widths (i : Nat) (hi : i < g.actions.length) : (p.row i).length = g.actionCount i := by
    have inside : i < p.length := hi.trans_eq width.symm
    simpa only [Profile.row, List.getElem?_eq_getElem inside, Option.getD_some] using sizes i inside
  have mass (i : Nat) (hi : i < g.actions.length) : ((p.row i).map Rational.toRat).sum = 1 := by
    have h := (distribution i hi).2
    rw [← widths i hi] at h
    exact (congrArg List.sum (values_of_row (p.row i))).symm.trans h
  have spec (i : Nat) (hi : i < g.actions.length) := roundRow_spec grid gridPos (p.row i) (by
    intro q hq
    have prob := (Rational.probability_iff q).mp (probabilities i q hq)
    exact ⟨((Rational.valid_iff q).mp prob.1).1, prob.2.1⟩) (mass i hi)
  have widths' (i : Nat) (hi : i < g.actions.length) : (out.row i).length = g.actionCount i := by
    rw [roundProfile_row, roundRow_length, widths i hi]
  have probs' (i : Nat) (hi : i < g.actions.length) : ∀ q ∈ out.row i, Rational.probability q = true := by
    rw [roundProfile_row]
    exact (spec i hi).1
  constructor
  · apply checkMixedProfile_complete g out (by simpa only [out, roundProfile, List.length_map] using width)
      widths' probs'
    intro i hi
    refine ⟨fun j _ => (probabilityAt_unit (out.row i) (probs' i hi) j).2.1, ?_⟩
    rw [← widths' i hi]
    change ((List.range (out.row i).length).map fun j => (probabilityAt (out.row i) j).toRat).sum = 1
    rw [values_of_row, roundProfile_row]
    exact (spec i hi).2.1
  · intro i hi j hj
    have inside : j < (p.row i).length := (widths i hi).symm ▸ hj
    have inside' : j < (roundRow grid (p.row i)).length := by rwa [roundRow_length]
    have h := (spec i hi).2.2 j inside
    simpa only [Profile.toRat, Profile.prob, roundProfile_row, probabilityAt,
      List.getElem?_eq_getElem inside, List.getElem?_eq_getElem inside', Option.getD_some,
      widths i hi] using h

private theorem expected_error (a : PayoffMatrix) (i n : Nat) {limit err : Rat}
    (limitNonnegative : 0 ≤ limit)
    (bounded : ∀ j < n, |(a.entry i j).toRat| ≤ limit) {p q : Nat → Rat}
    (close : ∀ j < n, |q j - p j| ≤ err) :
    |a.expected i n q - a.expected i n p| ≤ (n : Rat) * (err * limit) := by
  unfold PayoffMatrix.expected
  rw [← List.sum_toFinset _ List.nodup_range, ← List.sum_toFinset _ List.nodup_range,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ (List.range n).toFinset, |q j * (a.entry i j).toRat - p j * (a.entry i j).toRat| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ (List.range n).toFinset, err * limit := by
      apply Finset.sum_le_sum
      intro j hj
      have inside := List.mem_range.mp (List.mem_toFinset.mp hj)
      rw [← sub_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (bounded j inside) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (close j inside) limitNonnegative)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup List.nodup_range, List.length_range]

private theorem payoff_perturbation {rows columns : List Unit} {a b : PayoffMatrix}
    {actions : Nat} (rowBound : rows.length ≤ actions) (colBound : columns.length ≤ actions) (grid : Nat) (gridPos : 0 < grid) {limit : Rat}
    (limitNonnegative : 0 ≤ limit)
    (boundA : ∀ i < rows.length, ∀ j < columns.length, |(a.entry i j).toRat| ≤ limit)
    (boundB : ∀ i < columns.length, ∀ j < rows.length, |(b.entry i j).toRat| ≤ limit)
    (p : Profile) (mixed : checkMixedProfile ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let q := roundProfile grid p
    ∀ i < g.actions.length, ∀ j < g.actionCount i,
      |g.actionPayoff q.toRat i j - g.actionPayoff p.toRat i j| ≤
        limit * (actions : Rat)^2 / grid := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let q := roundProfile grid p
  have coordinateBounds := (roundProfile_mixed g grid gridPos p mixed).2
  change ∀ i < g.actions.length, ∀ j < g.actionCount i,
    |g.actionPayoff q.toRat i j - g.actionPayoff p.toRat i j| ≤
      limit * (actions : Rat)^2 / grid
  intro i hi j hj
  change i < 2 at hi
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · have err := expected_error a j columns.length (err := (columns.length : Rat) / grid) limitNonnegative (boundA j hj)
      (fun t ht => (coordinateBounds 1 (by change 1 < 2; decide) t ht).1)
    have reorder : (columns.length : Rat) * ((columns.length : Rat) / grid * limit) =
        limit * (columns.length : Rat)^2 / grid := by ring
    rw [reorder] at err
    have bound : limit * (columns.length : Rat)^2 / grid ≤ limit * (actions : Rat)^2 / grid := by
      gcongr
    simpa [g, Game.actionPayoff, Edge.actionPayoff, Game.actionCount] using err.trans bound
  · have err := expected_error b j rows.length (err := (rows.length : Rat) / grid) limitNonnegative (boundB j hj)
      (fun t ht => (coordinateBounds 0 (by change 0 < 2; decide) t ht).1)
    have reorder : (rows.length : Rat) * ((rows.length : Rat) / grid * limit) =
        limit * (rows.length : Rat)^2 / grid := by ring
    rw [reorder] at err
    have bound : limit * (rows.length : Rat)^2 / grid ≤ limit * (actions : Rat)^2 / grid := by
      gcongr
    simpa [g, Game.actionPayoff, Edge.actionPayoff, Game.actionCount] using err.trans bound

/-- On a bimatrix game with absolute payoffs bounded by `limit`,
rounding adds at most twice the uniform payoff perturbation to the WSNE
tolerance. -/
theorem roundProfile_checked_of_le {rows columns : List Unit} {a b : PayoffMatrix}
    {actions : Nat} (rowBound : rows.length ≤ actions) (colBound : columns.length ≤ actions) (grid : Nat) (gridPos : 0 < grid) {limit : Rat}
    (limitNonnegative : 0 ≤ limit)
    (boundA : ∀ i < rows.length, ∀ j < columns.length, |(a.entry i j).toRat| ≤ limit)
    (boundB : ∀ i < columns.length, ∀ j < rows.length, |(b.entry i j).toRat| ≤ limit)
    (valid : (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).valid = true)
    (ε δ : Rational) (εDen : 0 < ε.denominator) (δDen : 0 < δ.denominator)
    (tolerance : ε.toRat + 2 * (limit * (actions : Rat)^2 / grid) ≤ δ.toRat)
    (p : Profile) (accepted : checkSupportedProfile ε ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ p = true) :
    checkSupportedProfile δ ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ (roundProfile grid p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let q := roundProfile grid p
  obtain ⟨mixed, supported⟩ := (checkSupportedProfile_iff ε g p valid εDen).mp accepted
  obtain ⟨qMixed, coordinates⟩ := roundProfile_mixed g grid gridPos p mixed
  have oldNonnegative := checkMixedProfile_sound g p mixed
  have perturb := payoff_perturbation rowBound colBound grid gridPos limitNonnegative boundA boundB p mixed
  apply (checkSupportedProfile_iff δ g q valid δDen).mpr
  refine ⟨qMixed, ?_⟩
  intro i hi j hj k hk played
  have oldPlayed : 0 < p.toRat i j := by
    apply lt_of_le_of_ne ((oldNonnegative i hi).1 j hj)
    intro zero
    exact (ne_of_gt played) ((coordinates i hi j hj).2 zero.symm)
  have current := supported i hi j hj k hk oldPlayed
  have lower := (abs_le.mp (perturb i hi j hj)).1
  have upper := (abs_le.mp (perturb i hi k hk)).2
  exact (show g.actionPayoff q.toRat i k - g.actionPayoff q.toRat i j ≤
    ε.toRat + 2 * (limit * (actions : Rat)^2 / grid) by linarith only [current, lower, upper]).trans tolerance

theorem roundProfile_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (size : rows.length = columns.length) (grid : Nat) (gridPos : 0 < grid) {limit : Rat}
    (limitNonnegative : 0 ≤ limit)
    (boundA : ∀ i < rows.length, ∀ j < columns.length, |(a.entry i j).toRat| ≤ limit)
    (boundB : ∀ i < columns.length, ∀ j < rows.length, |(b.entry i j).toRat| ≤ limit)
    (valid : (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).valid = true)
    (ε δ : Rational) (εDen : 0 < ε.denominator) (δDen : 0 < δ.denominator)
    (tolerance : ε.toRat + 2 * (limit * (columns.length : Rat)^2 / grid) ≤ δ.toRat)
    (p : Profile) (accepted : checkSupportedProfile ε ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ p = true) :
    checkSupportedProfile δ ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ (roundProfile grid p) = true := by
  exact roundProfile_checked_of_le size.le le_rfl grid gridPos limitNonnegative boundA boundB valid
    ε δ εDen δDen tolerance p accepted

end TFNP.Polymatrix.GridRounding
