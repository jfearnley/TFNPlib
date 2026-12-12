import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.Stages.BimatrixStageTwo

/-!
# Payoff pairs for the dual column simulation

The two columns incident to a row with two twos have three distinct
designated rows. At the common row the entries are `(2, 2)`. At the
other two rows they are `(1, 0)` and `(0, 1)`. All remaining pairs
are zero. This is the input to the encoding in §6.2.

## References

Batziou, Fearnley, Ghosh and Savani, §6.2 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#S6.SS2).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open BimatrixStageOne (two)
open ReBimatrix (SmallPayoff)

theorem two_row_unique {a : PayoffMatrix} {n j i : Nat}
    (shape : BimatrixStageTwo.ColumnShape ((List.range n).map fun t => a.entry t j)) (hi : i < n)
    (value : a.entry i j = two) :
    ∀ t < n, a.entry t j = two ↔ t = i := by
  let found := (List.range n).filter (fun t => a.entry t j == two)
  have upper : found.length ≤ 1 := by
    simp only [found, ← List.countP_eq_length_filter]
    have col := shape.2.1
    simpa only [List.countP_map, Function.comp_def] using col
  have member (t : Nat) (ht : t < n) (entry : a.entry t j = two) : t ∈ found :=
    List.mem_filter.mpr ⟨List.mem_range.mpr ht, beq_iff_eq.mpr entry⟩
  have size : found.length = 1 := by
    have lower := List.length_pos_of_mem (member i hi value)
    omega
  obtain ⟨t, eq⟩ := List.length_eq_one_iff.mp size
  have iEq := List.mem_singleton.mp (eq ▸ member i hi value)
  intro r hr
  constructor
  · intro entry
    exact (List.mem_singleton.mp (eq ▸ member r hr entry)).trans iEq.symm
  · rintro rfl
    exact value

private theorem column_eq {a : PayoffMatrix} {n j i u : Nat} (shape : BimatrixStageTwo.CoveredMatrix n a)
    (hj : j < n) (hi : i < n) (value : a.entry i j = two)
    (ones : ∀ t < n, a.entry t j = Rational.one ↔ t = u) :
    ∀ t < n, a.entry t j = if t = i then two else if t = u then Rational.one else Rational.zero := by
  intro t ht
  by_cases same : t = i
  · rw [same, ite_eq_left rfl]
    exact value
  rw [ite_eq_right same]
  by_cases single : t = u
  · rw [ite_eq_left single]
    exact (ones t ht).mpr single
  · rw [ite_eq_right single]
    have allowed : SmallPayoff (a.entry t j) :=
      (shape.2.1 j hj).1 _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
    rcases allowed with zero | one | eqTwo
    · exact zero
    · exact (single ((ones t ht).mp one)).elim
    · exact (same ((two_row_unique (shape.2.1 j hj) hi value t ht).mp eqTwo)).elim

theorem paired_columns {a : PayoffMatrix} {n i j k : Nat}
    (shape : BimatrixStageTwo.CoveredMatrix n a)
    (hi : i < n) (hj : j < n) (hk : k < n) (distinct : j ≠ k)
    (left : a.entry i j = two) (right : a.entry i k = two) :
    ∃ u < n, ∃ v < n, u ≠ v ∧ i ≠ u ∧ i ≠ v ∧
      (∀ t < n, a.entry t j = if t = i then two else if t = u then Rational.one else Rational.zero) ∧
      (∀ t < n, a.entry t k = if t = i then two else if t = v then Rational.one else Rational.zero) := by
  obtain ⟨u, hu, v, hv, separate, oneLeft, oneRight⟩ := shape.2.2.1 i hi j hj k hk distinct left right
  have different (j : Nat) {u : Nat} (value : a.entry i j = two)
      (one : ∀ t < n, a.entry t j = Rational.one ↔ t = u) : i ≠ u := by
    intro same
    have eq := (one i hi).mpr same
    exact (by decide : two ≠ Rational.one) (value.symm.trans eq)
  exact ⟨u, hu, v, hv, separate, different j left oneLeft, different k right oneRight,
    column_eq shape hj hi left oneLeft, column_eq shape hk hi right oneRight⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
