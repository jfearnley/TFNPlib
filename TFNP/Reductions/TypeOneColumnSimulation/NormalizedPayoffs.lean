import TFNP.Reductions.TypeOneColumnSimulation.PayoffRecovery

/-!
# Equilibrium after conditioning on the retained actions

Every recovered action in support is compared with every legal source
deviation. For the passive player the source payoff is exactly the
simulated payoff divided by the original row mass. For the active
player the two approximation errors are amplified by the retained
column mass.

## References

Batziou, Fearnley, Ghosh and Savani, Appendix D, Lemmas 19–20 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#A4).
-/

namespace TFNP.TypeOneColumnSimulation

open Polymatrix

private theorem tolerance_lt_response {n : Nat} (npos : 0 < n) {ε : Rat}
    (small : ε ≤ 1 / (528 * (n : Rat)^2)) : ε < 1 / (3 * (n : Rat)) := by
  have hn : (1 : Rat) ≤ n := by exact_mod_cast npos
  apply small.trans_lt
  apply (div_lt_div_iff_of_pos_left (by norm_num) (by positivity) (by positivity)).mpr
  nlinarith

private theorem scaled_gap {gap mass scale err : Rat} (scalePos : 0 < scale)
    (lower : 1 / scale ≤ mass) (errNonneg : 0 ≤ err) (estimate : mass * gap ≤ err) :
    gap ≤ scale * err := by
  have massPos := (div_pos (by norm_num : (0 : Rat) < 1) scalePos).trans_le lower
  apply (mul_le_mul_iff_right₀ massPos).mp
  calc
    mass * gap ≤ err := estimate
    _ = (1 / scale) * (scale * err) := by field_simp
    _ ≤ mass * (scale * err) := mul_le_mul_of_nonneg_right lower (mul_nonneg scalePos.le errNonneg)

private theorem expected_mul_mass (m : PayoffMatrix) (i n : Nat) (p w : Nat → Rat) (mass : Rat)
    (scale : ∀ j < n, mass * p j = w j) :
    mass * m.expected i n p = m.expected i n w := by
  rw [PayoffMatrix.expected, PayoffMatrix.expected, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  rw [← mul_assoc, scale j (List.mem_range.mp hj)]

private theorem left_gap {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (npos : 0 < n) (rows : List Unit) (size : rows.length = n)
    {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2 rows a b ε x y)
    (nonnegative : 0 ≤ ε) (small : ε ≤ 1 / (528 * (n : Rat)^2))
    (v : Nat → Rat)
    (scale : let parts := (List.range n).partition (selectedColumn level a)
      ∀ j < n, retainedColumnMass parts.1 parts.2 ε y * v j = columnWeight parts.1 ε y j)
    {i k : Nat} (hi : i < n) (hk : k < n) (played : 0 < x (.original i)) :
    a.expected k n v - a.expected i n v ≤ 17088 * (n : Rat)^2 * ε := by
  let parts := (List.range n).partition (selectedColumn level a)
  let mass := retainedColumnMass parts.1 parts.2 ε y
  let w := columnWeight parts.1 ε y
  have hn : (1 : Rat) ≤ n := by exact_mod_cast npos
  have small' := tolerance_lt_response npos small
  have left := abs_le.mp (original_rowPayoff_error source npos rows size eq nonnegative small' hi)
  have alternative := abs_le.mp (original_rowPayoff_error source npos rows size eq nonnegative small' hk)
  have drop := eq.leftDeviation _ (originalRow_mem _ _ (size.symm ▸ hi))
    _ (originalRow_mem _ _ (size.symm ▸ hk)) played
  change _ ∧ _ ≤ 44 * (n : Rat) * ε at left alternative
  have leftUpper : tablePayoff (columnActions parts.1 parts.2) y (leftPayoff level a (.original i)) -
      a.expected i n w ≤ 44 * (n : Rat) * ε := left.2
  have rightLower : -(44 * (n : Rat) * ε) ≤
      tablePayoff (columnActions parts.1 parts.2) y (leftPayoff level a (.original k)) -
      a.expected k n w := alternative.1
  have estimate : mass * (a.expected k n v - a.expected i n v) ≤ 89 * (n : Rat) * ε := by
    rw [mul_sub, expected_mul_mass _ _ _ _ _ _ scale, expected_mul_mass _ _ _ _ _ _ scale]
    have extra := mul_le_mul_of_nonneg_right hn nonnegative
    linarith
  have lower := (recovery_mass_bounds source npos rows size eq nonnegative small).2
  calc
    _ ≤ (192 * (n : Rat)) * (89 * (n : Rat) * ε) :=
      scaled_gap (by positivity) lower (by positivity) estimate
    _ = _ := by ring

private theorem right_gap {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (npos : 0 < n) (rows : List Unit) (size : rows.length = n)
    {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2 rows a b ε x y)
    (nonnegative : 0 ≤ ε) (small : ε ≤ 1 / (528 * (n : Rat)^2))
    (u : Nat → Rat) (scale : ∀ i < rows.length, originalRowMass rows x * u i = x (.original i))
    {j k : Nat} (hj : j < n) (hk : k < n)
    (played : 0 < columnWeight ((List.range n).partition (selectedColumn level a)).1 ε y j) :
    b.expected k rows.length u - b.expected j rows.length u ≤ 48 * (n : Rat) * ε := by
  let parts := (List.range n).partition (selectedColumn level a)
  let cs := columnActions parts.1 parts.2
  let rs := rowActions parts.1 rows
  let representative := fun i => if i ∈ parts.1 then ColumnAction.trigger i else .original i
  have hs : parts.1.Nodup := by
    simp only [parts, List.partition_eq_filter_filter]
    exact List.nodup_range.filter _
  have untouched (i : Nat) (hi : i < n) (absent : i ∉ parts.1) : i ∈ parts.2 :=
    partition_untouched.mpr ⟨hi, Bool.eq_false_iff.mpr (fun h => absent (partition_selected.mpr ⟨hi, h⟩))⟩
  have representative_mem (i : Nat) (hi : i < n) : representative i ∈ cs := by
    by_cases h : i ∈ parts.1
    · simpa only [representative, ite_eq_left h] using (gadgetColumns_mem parts.1 parts.2 h).2.2
    · simpa only [representative, ite_eq_right h, rs, PayoffMatrix.expected] using originalColumn_mem parts.1 parts.2 (untouched i hi h)
  obtain ⟨_, c, hc, floor⟩ := response_floors source npos rows size eq
  have available : ∃ c ∈ cs, ε < tablePayoff rs x (rightPayoff b c) :=
    ⟨c, hc, (tolerance_lt_response npos small).trans_le floor⟩
  change 0 < columnWeight parts.1 ε y j at played
  have support : 0 < y (representative j) := by
    by_cases member : j ∈ parts.1
    · have kept : 11 * ε ≤ blockMass y j := by
        by_contra! h
        simp only [columnWeight, ite_eq_left member, ite_eq_right (not_le.mpr h), lt_irrefl] at played
      have first : 0 < y (.first j) := by
        simpa only [columnWeight, ite_eq_left member, ite_eq_left kept] using played
      have second := eq.rightNonnegative _ (gadgetColumns_mem parts.1 parts.2 member).2.1
      have positive : 0 < blockMass y j := add_pos_of_pos_of_nonneg first second
      simpa only [representative, ite_eq_left member] using
        surviving_block_plays_trigger eq nonnegative available hs member positive kept
          (encoded_large_witness source rows size y eq.rightNonnegative member)
    · simpa only [representative, columnWeight, ite_eq_right member] using played
  have payoff (i : Nat) :
      tablePayoff rs x (rightPayoff b (representative i)) =
        originalRowMass rows x * b.expected i rows.length u := by
    rw [expected_mul_mass _ _ _ _ _ _ scale]
    obtain ⟨trigger, original⟩ := encoded_columnPayoff b parts.1 rows x i
    by_cases h : i ∈ parts.1
    · simpa only [representative, ite_eq_left h, rs, PayoffMatrix.expected] using trigger
    · simpa only [representative, ite_eq_right h, rs, PayoffMatrix.expected] using original
  have estimate := eq.rightDeviation _ (representative_mem j hj) _ (representative_mem k hk) support
  rw [payoff, payoff, ← mul_sub] at estimate
  have lower := (recovery_mass_bounds source npos rows size eq nonnegative small).1
  exact scaled_gap (by positivity) lower nonnegative estimate

/-- Conditioning amplifies the target tolerance by at most a quadratic
factor. The payoff comparison includes deviations outside the support. -/
theorem normalized_wellSupported {level : Level} {rows columns : List Unit} {a b : PayoffMatrix}
    (source : SourcePayoffs level columns.length a b) (npos : 0 < columns.length)
    (size : rows.length = columns.length) {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level ((List.range columns.length).partition (selectedColumn level a)).1
      ((List.range columns.length).partition (selectedColumn level a)).2 rows a b ε x y)
    (nonnegative : 0 ≤ ε) (small : ε ≤ 1 / (528 * (columns.length : Rat)^2))
    (p : Nat → Nat → Rat)
    (leftScale : ∀ i < rows.length, originalRowMass rows x * p 0 i = x (.original i))
    (rightScale : let parts := (List.range columns.length).partition (selectedColumn level a)
      ∀ j < columns.length, retainedColumnMass parts.1 parts.2 ε y * p 1 j = columnWeight parts.1 ε y j) :
    (⟨[rows, columns], [⟨0, 1, a, b⟩]⟩ : Game).WellSupported (17088 * (columns.length : Rat)^2 * ε) p := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  obtain ⟨row, col⟩ := recovery_mass_bounds source npos rows size eq nonnegative small
  have rowPositive := (div_pos (by norm_num : (0 : Rat) < 1) (by positivity)).trans_le row
  have colPositive := (div_pos (by norm_num : (0 : Rat) < 1) (by positivity)).trans_le col
  have nOne : (1 : Rat) ≤ columns.length := by exact_mod_cast npos
  intro player playerBound i hi k hk played
  change player < 2 at playerBound
  have cases : player = 0 ∨ player = 1 := by omega
  rcases cases with rfl | rfl
  · change i < rows.length at hi
    change k < rows.length at hk
    have positive := mul_pos rowPositive played
    rw [leftScale i hi] at positive
    have gap := left_gap source npos rows size eq nonnegative small (p 1) rightScale
      (size ▸ hi) (size ▸ hk) positive
    simpa [g, Game.actionPayoff, Edge.actionPayoff, Game.actionCount] using gap
  · change i < columns.length at hi
    change k < columns.length at hk
    have positive := mul_pos colPositive played
    rw [rightScale i hi] at positive
    have gap := right_gap source npos rows size eq nonnegative small (p 0) leftScale hi hk positive
    have bound : 48 * (columns.length : Rat) * ε ≤ 17088 * (columns.length : Rat)^2 * ε := by
      apply mul_le_mul_of_nonneg_right _ nonnegative
      nlinarith
    simpa [g, Game.actionPayoff, Edge.actionPayoff, Game.actionCount] using gap.trans bound

end TFNP.TypeOneColumnSimulation
