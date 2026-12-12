import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Construction

/-!
# Recovery after a type-one single column simulation

Take the mass on the original row actions and condition on those
actions. For a simulated column, use its first copy when the total
mass on the first two copies reaches the paper's cutoff. The untouched
columns retain their mass. Renormalize the resulting column weights.

The lemmas below identify the rational normalization and quantify the
local payoff error in terms of the imbalance between the first two
copies of a column.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two four)

def rescaleProbability (mass q : Rational) : Rational :=
  (⟨q.numerator * Int.ofNat mass.denominator, q.denominator * mass.numerator.natAbs⟩ : Rational).normalize

def normalizeWeights (weights : List Rational) : List Rational :=
  let mass := sumRaw weights
  weights.map (rescaleProbability mass)

def retainedColumnWeight (cutoff : Rational) (selected untouched : List Nat)
    (weights : List Rational) (j : Nat) : Rational :=
  let k := selected.idxOf j
  if k < selected.length then
    let first := probabilityAt weights (3 * k)
    let second := probabilityAt weights (3 * k + 1)
    if cutoff.le (first.addRaw second) then first else Rational.zero
  else
    probabilityAt weights (3 * selected.length + untouched.idxOf j)

def recover (level : Level) (ε : Rational) (rows columns : List Unit)
    (active : PayoffMatrix) (p : Profile) : Profile :=
  let partition := (List.range columns.length).partition (selectedColumn level active)
  let rowWeights := (List.range rows.length).map fun i => p.prob 0 (2 * partition.1.length + i)
  let cutoff := ε.mulRaw ⟨11, 1⟩
  let columnWeights := (List.range columns.length).map
    (retainedColumnWeight cutoff partition.1 partition.2 (p.row 1))
  [normalizeWeights rowWeights, normalizeWeights columnWeights]

def recoverPlayer (level : Level) (ε : Rational) (columnPlayer : Bool) (g : Game) (p : Profile) : Profile :=
  match g.actions, g.edges with
  | [rows, columns], [edge] =>
    if columnPlayer then
      match recover level ε columns rows edge.rightPayoff [p.row 1, p.row 0] with
      | [left, right] => [right, left]
      | _ => p
    else recover level ε rows columns edge.leftPayoff p
  | _, _ => p

theorem rescaleProbability_toRat (mass q : Rational) (mq : 0 < mass.denominator)
    (qq : 0 < q.denominator) (hm : 0 < mass.toRat) :
    (rescaleProbability mass q).toRat = q.toRat / mass.toRat := by
  have massDen : (0 : Rat) < (mass.denominator : Rat) := by exact_mod_cast mq
  have massNum : 0 < mass.numerator := by
    rw [Rational.toRat_eq_div] at hm
    have h := (lt_div_iff₀ massDen).mp hm
    exact_mod_cast (show (0 : Rat) < (mass.numerator : Rat) by simpa only [zero_mul] using h)
  have absNum : (mass.numerator.natAbs : Rat) = (mass.numerator : Rat) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : Int => (z : Rat)) (Int.natAbs_of_nonneg massNum.le)
  rw [rescaleProbability, Rational.normalize_toRat, Rational.toRat_eq_div, Rational.toRat_eq_div q,
    Rational.toRat_eq_div mass]
  simp only [Int.cast_mul, Nat.cast_mul, absNum, div_div_eq_mul_div]
  change (q.numerator : Rat) * mass.denominator / ((q.denominator : Rat) * mass.numerator) =
    (q.numerator : Rat) / q.denominator * mass.denominator / mass.numerator
  have qDen : (q.denominator : Rat) ≠ 0 := by exact_mod_cast qq.ne'
  have mNum : (mass.numerator : Rat) ≠ 0 := by exact_mod_cast massNum.ne'
  field_simp

/-- The rational operations compute ordinary conditioning on the weight sum. -/
theorem normalizeWeights_toRat (weights : List Rational) (den : ∀ q ∈ weights, 0 < q.denominator)
    (mass : 0 < (weights.map Rational.toRat).sum) :
    (normalizeWeights weights).map Rational.toRat =
      weights.map (fun q => q.toRat / (weights.map Rational.toRat).sum) := by
  obtain ⟨positive, total⟩ := sumRaw_spec weights den
  unfold normalizeWeights
  rw [List.map_map]
  apply List.map_congr_left
  intro q hq
  change (rescaleProbability (sumRaw weights) q).toRat = _
  rw [rescaleProbability_toRat _ _ positive (den q hq) (total.symm ▸ mass), total]

/-- An encoded source payoff agrees with its old payoff weighted by the
first copy when the second copy has twice that mass. Away from that
ratio, the error is bounded by the imbalance times half the large payoff. -/
theorem encodingPart_error (level : Level) (q : Rational) (x y : Rat)
    (allowed : ReBimatrix.SmallPayoff q ∨ q = level.large) :
    |x * (encodingPart level false q).toRat + y * (encodingPart level true q).toRat - x * q.toRat| ≤
      level.half.toRat * |y - 2 * x| := by
  let a := (encodingPart level false q).toRat
  let b := (encodingPart level true q).toRat
  let k := level.half.toRat
  have canonical : q = Rational.zero ∨ q = Rational.one ∨ q = two ∨ q = level.large := by
    rcases allowed with small | high
    · exact small.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun eq => Or.inr (Or.inl eq))))
    · exact Or.inr (Or.inr (Or.inr high))
  have parts : q.toRat = a + 2 * b ∧ 0 ≤ b ∧ b ≤ k := by
    cases level <;> rcases canonical with rfl | rfl | rfl | rfl <;>
      norm_num [a, b, k, encodingPart, Level.large, Level.half, Rational.toRat_eq_div,
        Rational.zero, Rational.one, two, four, ReBimatrix.eight]
  change |x * a + y * b - x * q.toRat| ≤ k * |y - 2 * x|
  calc
    _ = |b * (y - 2 * x)| := by
      rw [parts.1]
      congr 1
      ring
    _ = b * |y - 2 * x| := by rw [abs_mul, abs_of_nonneg parts.2.1]
    _ ≤ _ := mul_le_mul_of_nonneg_right parts.2.2 (abs_nonneg _)

/-- The surviving double-column blocks and untouched columns retain
enough mass. The tolerance bound ensures that discarding at most n
blocks of mass below 11ε loses at most 1/(48n). -/
theorem retainedBlockMass_lower_bound (n : Nat) (ε unselectedMass : Rat) (blocks : List Rat)
    (npos : 0 < n) (nonnegative : 0 ≤ ε) (length : blocks.length ≤ n)
    (small : ε ≤ 1 / (528 * (n : Rat)^2))
    (before : 1 / (24 * (n : Rat)) ≤ blocks.sum + unselectedMass) :
    1 / (48 * (n : Rat)) ≤ (blocks.filter fun p => decide (11 * ε ≤ p)).sum + unselectedMass := by
  let keep := fun p : Rat => decide (11 * ε ≤ p)
  let discarded := blocks.filter fun p => !keep p
  have splitMass := (List.filter_append_perm keep blocks).sum_eq
  rw [List.sum_append] at splitMass
  have cost := List.sum_le_sum (l := discarded) (f := id) (g := Function.const Rat (11 * ε)) (by
    intro q hq
    have light := (List.mem_filter.mp hq).2
    have smallWeight : ¬ 11 * ε ≤ q := by simpa [keep] using light
    exact (lt_of_not_ge smallWeight).le)
  simp only [List.map_id, List.map_const, List.sum_replicate, nsmul_eq_mul] at cost
  have card : (discarded.length : Rat) ≤ (n : Rat) := by
    exact_mod_cast (List.length_filter_le .. |>.trans length)
  have costBound := cost.trans (mul_le_mul_of_nonneg_right card (by positivity))
  have nRat : (0 : Rat) < n := by exact_mod_cast npos
  have loss : (n : Rat) * (11 * ε) ≤ 1 / (48 * (n : Rat)) := by
    apply (le_div_iff₀ (by positivity : 0 < 48 * (n : Rat))).mpr
    have h := (le_div_iff₀ (by positivity : 0 < 528 * (n : Rat)^2)).mp small
    nlinarith only [h]
  have twice : 1 / (24 * (n : Rat)) = 2 * (1 / (48 * (n : Rat))) := by
    field_simp
    norm_num
  change 1 / (48 * (n : Rat)) ≤ (blocks.filter keep).sum + unselectedMass
  change (blocks.filter keep).sum + discarded.sum = blocks.sum at splitMass
  linarith [costBound.trans loss]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
