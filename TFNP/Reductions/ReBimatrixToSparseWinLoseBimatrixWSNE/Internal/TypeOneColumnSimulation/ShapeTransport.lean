import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.FirstShape

/-!
# Transporting payoff restrictions through a simulation

Row and column shapes depend on the multiset of nonzero payoffs.
On a valid rational payoff list, every entry removed by the nonzero
filter is the canonical zero allowed by all the shape predicates.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two four ZeroOrOne)
open ReBimatrix (SmallPayoff nonzeroCount eight)

private theorem eq_zero_of_numerator_zero (q : Rational) (valid : q.valid = true)
    (zero : q.numerator = 0) : q = Rational.zero := by
  obtain ⟨numerator, denominator⟩ := q
  change numerator = 0 at zero
  subst numerator
  have h := ((Rational.valid_iff _).mp valid).2
  change Nat.gcd 0 denominator = 1 at h
  rw [Nat.gcd_zero_left] at h
  subst denominator
  rfl

/-- The slice on the right may add or remove zeros and permute entries. -/
abbrev SameNonzero (xs ys : List Rational) : Prop :=
  (nonzeroPayoffs xs).Perm (nonzeroPayoffs ys)

theorem SameNonzero.all {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) {P : Rational → Prop} (zero : P Rational.zero)
    (allowed : ∀ q ∈ xs, P q) : ∀ q ∈ ys, P q := by
  intro q hq
  by_cases h : q.numerator = 0
  · rw [eq_zero_of_numerator_zero q (valid q hq) h]
    exact zero
  · exact allowed q (List.mem_filter.mp (same.mem_iff.mpr (List.mem_filter.mpr ⟨hq, bne_iff_ne.mpr h⟩))).1

theorem SameNonzero.count {xs ys : List Rational} (same : SameNonzero xs ys)
    (test : Rational → Bool) (nonzero : ∀ q, test q → q.numerator ≠ 0) :
    xs.countP test = ys.countP test := by
  rw [← countP_nonzeroPayoffs xs test (fun q _ => nonzero q),
    ← countP_nonzeroPayoffs ys test (fun q _ => nonzero q)]
  exact same.countP_congr (fun _ _ => rfl)

theorem SameNonzero.nonzeroCount {xs ys : List Rational} (same : SameNonzero xs ys) :
    nonzeroCount xs = nonzeroCount ys := by
  rw [← nonzeroPayoffs_length, ← nonzeroPayoffs_length]
  exact same.length_eq

theorem SameNonzero.valueCount {xs ys : List Rational} (same : SameNonzero xs ys)
    (v : Rational) (nonzero : v.numerator ≠ 0) : xs.countP (· == v) = ys.countP (· == v) :=
  same.count _ (fun _ h => beq_iff_eq.mp h ▸ nonzero)

theorem SameNonzero.reRow {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) (shape : ReBimatrix.RowShape xs) :
    ReBimatrix.RowShape ys := by
  rcases shape with ⟨small, count⟩ | ⟨large, count⟩
  · exact Or.inl ⟨same.all valid (Or.inl rfl) small, same.nonzeroCount ▸ count⟩
  · exact Or.inr ⟨same.all valid (Or.inl rfl) large, same.nonzeroCount ▸ count⟩

theorem SameNonzero.reColumn {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) (shape : ReBimatrix.ColumnShape xs) :
    ReBimatrix.ColumnShape ys := by
  rcases shape with ⟨low, lower, upper⟩ | ⟨high, eightCount, count⟩
  · exact Or.inl ⟨same.all valid (Or.inl rfl) low, same.nonzeroCount ▸ lower, same.nonzeroCount ▸ upper⟩
  · have countEight := same.count (·.numerator == 8) (fun q h => by
      rw [beq_iff_eq.mp h]
      decide)
    exact Or.inr ⟨same.all valid (Or.inl (Or.inl rfl)) high, countEight ▸ eightCount, same.nonzeroCount ▸ count⟩

theorem SameNonzero.stageOneRow {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) (shape : BimatrixStageOne.RowShape xs) :
    BimatrixStageOne.RowShape ys := by
  rcases shape with ⟨low, count⟩ | ⟨medium, twoCount, count⟩ | ⟨high, count⟩
  · exact Or.inl ⟨same.all valid (Or.inl rfl) low, same.nonzeroCount ▸ count⟩
  · exact Or.inr (Or.inl ⟨same.all valid (Or.inl rfl) medium,
      same.valueCount two (by decide) ▸ twoCount, same.nonzeroCount ▸ count⟩)
  · exact Or.inr (Or.inr ⟨same.all valid (Or.inl rfl) high, same.nonzeroCount ▸ count⟩)

theorem SameNonzero.stageOneColumn {xs ys : List Rational} (same : SameNonzero xs ys)
    (valid : ∀ q ∈ ys, q.valid = true) (shape : BimatrixStageOne.ColumnShape xs) :
    BimatrixStageOne.ColumnShape ys := by
  rcases shape with ⟨medium, twoCount, count⟩ | ⟨high, fourCount, count⟩
  · exact Or.inl ⟨same.all valid (Or.inl rfl) medium,
      same.valueCount two (by decide) ▸ twoCount, same.nonzeroCount ▸ count⟩
  · exact Or.inr ⟨same.all valid (Or.inl (Or.inl rfl)) high,
      same.valueCount four (by decide) ▸ fourCount, same.nonzeroCount ▸ count⟩

theorem nonzeroPayoffs_idem (xs : List Rational) : nonzeroPayoffs (nonzeroPayoffs xs) = nonzeroPayoffs xs := by
  unfold nonzeroPayoffs
  rw [List.filter_filter]
  congr 1
  funext q
  exact Bool.and_self _

theorem sameNonzero_of_filtered_eq {xs ys : List Rational}
    (same : nonzeroPayoffs ys = xs) (filtered : nonzeroPayoffs xs = xs) : SameNonzero xs ys := by
  unfold SameNonzero
  rw [same, filtered]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
