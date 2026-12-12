import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.InputConditions

/-!
# Using stage-one matrices as simulation inputs

The covered stage-one invariant supplies every payoff and best-response
condition of the simulation. A stage-one matrix also works as the
passive matrix when simulating the other player at level eight.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

theorem stageOne_entry_values {m : PayoffMatrix} {n i j : Nat}
    (shape : BimatrixStageOne.MatrixShape n m) (hi : i < n) (hj : j < n) :
    ReBimatrix.SmallPayoff (m.entry i j) ∨ m.entry i j = BimatrixStageOne.four := by
  have member : m.entry i j ∈ (List.range n).map (m.entry i) :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  rcases shape.1 i hi with ⟨low, _⟩ | ⟨medium, _, _⟩ | ⟨high, _⟩
  · exact Or.inl ((low _ member).elim Or.inl (fun one => Or.inr (Or.inl one)))
  · exact Or.inl (medium _ member)
  · exact (high _ member).elim (fun zero => Or.inl (Or.inl zero)) Or.inr

private theorem stageOne_passive_bounds {m : PayoffMatrix} {n : Nat}
    (shape : BimatrixStageOne.MatrixShape n m) :
    ∀ i < n, ∀ j < n, 0 ≤ (m.entry i j).toRat ∧ (m.entry i j).toRat ≤ 8 := by
  intro i hi j hj
  rcases stageOne_entry_values shape hi hj with (zero | one | two) | four
  · norm_num [zero]
  · norm_num [one]
  · norm_num [two, Rational.toRat_eq_div]
  · norm_num [four, BimatrixStageOne.four, Rational.toRat_eq_div]

theorem SourcePayoffs.ofStageOne {a b : PayoffMatrix} {n : Nat}
    (valid : a.valid n n = true) (active : BimatrixStageOne.CoveredMatrix n a)
    (passive : BimatrixStageOne.CoveredMatrix n b) : SourcePayoffs .four n a b :=
  ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp valid).1,
    fun _ hi _ hj => stageOne_entry_values active.1 hi hj,
    stageOne_passive_bounds passive.1, active.2, passive.2⟩

theorem SourcePayoffs.ofReAndStageOne {a b : PayoffMatrix} {n : Nat}
    (valid : a.valid n n = true) (active : ReBimatrix.MatrixShape n a)
    (passive : BimatrixStageOne.CoveredMatrix n b) : SourcePayoffs .eight n a b :=
  ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp valid).1,
    fun _ hi _ hj => reBimatrix_entry_values active hi hj,
    stageOne_passive_bounds passive.1, fun _ hj => reBimatrix_coverage active hj, passive.2⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
