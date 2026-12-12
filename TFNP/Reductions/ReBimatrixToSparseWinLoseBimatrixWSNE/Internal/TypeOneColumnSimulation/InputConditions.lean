import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.GadgetEquilibrium

/-!
# Payoff bounds and coverage for type-one simulations

A unit-or-larger entry in each opposing column gives a best-response
payoff of at least the reciprocal of the number of opposing actions.
The simulation preserves this coverage in both payoff matrices.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix
open BimatrixStageOne (two four)

structure SourcePayoffs (level : Level) (n : Nat) (a b : PayoffMatrix) : Prop where
  leftLength : a.length = n
  activeValues : ∀ i < n, ∀ j < n, ReBimatrix.SmallPayoff (a.entry i j) ∨ a.entry i j = level.large
  passiveBounds : ∀ j < n, ∀ i < n, 0 ≤ (b.entry j i).toRat ∧ (b.entry j i).toRat ≤ 8
  activeCoverage : ∀ j < n, ∃ i < n, 1 ≤ (a.entry i j).toRat
  passiveCoverage : ∀ i < n, ∃ j < n, 1 ≤ (b.entry j i).toRat

theorem partition_selected {level : Level} {a : PayoffMatrix} {n j : Nat} :
    j ∈ ((List.range n).partition (selectedColumn level a)).1 ↔
      j < n ∧ selectedColumn level a j = true := by
  simp only [List.partition_eq_filter_filter, List.mem_filter, List.mem_range]

theorem partition_untouched {level : Level} {a : PayoffMatrix} {n j : Nat} :
    j ∈ ((List.range n).partition (selectedColumn level a)).2 ↔
      j < n ∧ selectedColumn level a j = false := by
  simp only [List.partition_eq_filter_filter, List.mem_filter, List.mem_range, Function.comp_def,
    Bool.not_eq_true']

theorem rowAction_mem_iff (selected : List Nat) (rows : List Unit) (r : RowAction) :
    r ∈ rowActions selected rows ↔ match r with
    | .gadget j _ => j ∈ selected
    | .original i => i < rows.length := by
  cases r with
  | gadget j bit => cases bit <;> simp [rowActions, List.mem_flatMap]
  | original i => simp [rowActions, List.mem_flatMap]

theorem columnAction_mem_iff (selected untouched : List Nat) (c : ColumnAction) :
    c ∈ columnActions selected untouched ↔ match c with
    | .first j | .second j | .trigger j => j ∈ selected
    | .original j => j ∈ untouched := by
  cases c <;> simp [columnActions, List.mem_flatMap]

theorem encodingPart_bounds (level : Level) (second : Bool) (q : Rational) :
    0 ≤ (encodingPart level second q).toRat ∧ (encodingPart level second q).toRat ≤ 4 := by
  cases second <;> simp only [encodingPart, Bool.false_eq_true, ite_false, ite_true]
  all_goals repeat' split
  all_goals cases level <;> norm_num [Level.half, two, four, Rational.toRat_eq_div, Rational.zero, Rational.one]

theorem active_untouched_bounds {level : Level} {n : Nat} {a b : PayoffMatrix}
    (source : SourcePayoffs level n a b) {i j : Nat} (hi : i < n)
    (hj : j ∈ ((List.range n).partition (selectedColumn level a)).2) :
    0 ≤ (a.entry i j).toRat ∧ (a.entry i j).toRat ≤ 2 := by
  have ⟨inside, absent⟩ := partition_untouched.mp hj
  rcases source.activeValues i hi j inside with (zero | one | tw) | high
  · norm_num [zero]
  · norm_num [one]
  · norm_num [tw, Rational.toRat_eq_div]
  · have picked := (selectedColumn_iff level a j).mpr ⟨i, source.leftLength.symm ▸ hi, high⟩
    rw [absent] at picked
    contradiction

private theorem left_nonnegative {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (rows : List Unit) (size : rows.length = n) :
    let parts := (List.range n).partition (selectedColumn level a)
    ∀ i ∈ rowActions parts.1 rows, ∀ j ∈ columnActions parts.1 parts.2, 0 ≤ (leftPayoff level a i j).toRat := by
  dsimp only
  intro i hi j hj
  let parts := (List.range n).partition (selectedColumn level a)
  have ir := (rowAction_mem_iff parts.1 rows i).mp hi
  have jc := (columnAction_mem_iff parts.1 parts.2 j).mp hj
  cases i with
  | gadget k bit =>
    cases j <;> simp only [leftPayoff]
    all_goals try split
    all_goals norm_num [BimatrixStageOne.two, Rational.toRat_eq_div, Rational.zero, Rational.one]
  | original k =>
    cases j with
    | first t => exact (encodingPart_bounds level false (a.entry k t)).1
    | second t => exact (encodingPart_bounds level true (a.entry k t)).1
    | trigger t => simp [leftPayoff]
    | original t => exact (active_untouched_bounds source (size ▸ ir) jc).1

private theorem right_nonnegative {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (rows : List Unit) (size : rows.length = n) :
    let parts := (List.range n).partition (selectedColumn level a)
    ∀ j ∈ columnActions parts.1 parts.2, ∀ i ∈ rowActions parts.1 rows, 0 ≤ (rightPayoff b j i).toRat := by
  dsimp only
  intro j hj i hi
  let parts := (List.range n).partition (selectedColumn level a)
  have ir := (rowAction_mem_iff parts.1 rows i).mp hi
  have jc := (columnAction_mem_iff parts.1 parts.2 j).mp hj
  cases i with
  | gadget k bit =>
    cases j <;> simp only [rightPayoff]
    all_goals try split
    all_goals norm_num
  | original k =>
    cases j with
    | first t => simp [rightPayoff]
    | second t => simp [rightPayoff]
    | trigger t => exact (source.passiveBounds t (partition_selected.mp jc).1 k (size ▸ ir)).1
    | original t => exact (source.passiveBounds t (partition_untouched.mp jc).1 k (size ▸ ir)).1

theorem left_coverage {level : Level} {a : PayoffMatrix} {n : Nat}
    (coverage : BimatrixStageOne.ColumnCovered n a) (rows : List Unit) (size : rows.length = n) :
    let parts := (List.range n).partition (selectedColumn level a)
    ∀ j ∈ columnActions parts.1 parts.2, ∃ i ∈ rowActions parts.1 rows, 1 ≤ (leftPayoff level a i j).toRat := by
  dsimp only
  intro col hc
  let parts := (List.range n).partition (selectedColumn level a)
  have jc := (columnAction_mem_iff parts.1 parts.2 col).mp hc
  cases col with
  | first j =>
    exact ⟨.gadget j false, gadgetRow_mem _ _ jc false, by simp [leftPayoff, two, Rational.toRat_eq_div]⟩
  | second j =>
    exact ⟨.gadget j true, gadgetRow_mem _ _ jc true, by simp [leftPayoff]⟩
  | trigger j =>
    exact ⟨.gadget j false, gadgetRow_mem _ _ jc false, by simp [leftPayoff]⟩
  | original j =>
    obtain ⟨i, hi, payoff⟩ := coverage j (partition_untouched.mp jc).1
    exact ⟨.original i, originalRow_mem _ _ (size.symm ▸ hi), payoff⟩

theorem right_coverage {level : Level} {a b : PayoffMatrix} {n : Nat}
    (coverage : BimatrixStageOne.ColumnCovered n b) (rows : List Unit) (size : rows.length = n) :
    let parts := (List.range n).partition (selectedColumn level a)
    ∀ i ∈ rowActions parts.1 rows, ∃ j ∈ columnActions parts.1 parts.2, 1 ≤ (rightPayoff b j i).toRat := by
  dsimp only
  intro row hrow
  let parts := (List.range n).partition (selectedColumn level a)
  have ir := (rowAction_mem_iff parts.1 rows row).mp hrow
  cases row with
  | gadget j bit =>
    obtain ⟨first, second, _⟩ := gadgetColumns_mem parts.1 parts.2 ir
    cases bit
    · exact ⟨.second j, second, by simp [rightPayoff]⟩
    · exact ⟨.first j, first, by simp [rightPayoff]⟩
  | original i =>
    obtain ⟨j, hj, payoff⟩ := coverage i (size ▸ ir)
    cases selected : selectedColumn level a j
    · exact ⟨.original j, originalColumn_mem parts.1 _ (partition_untouched.mpr ⟨hj, selected⟩), payoff⟩
    · exact ⟨.trigger j, (gadgetColumns_mem _ parts.2 (partition_selected.mpr ⟨hj, selected⟩)).2.2, payoff⟩

/-- A normalized finite strategy has a coordinate at least 1/n if it
is spread over at most n actions. -/
theorem exists_heavy_action {α : Type} (actions : List α) (p : α → Rat) (n : Nat)
    (npos : 0 < n) (length : actions.length ≤ n) (total : (actions.map p).sum = 1)
    (nonnegative : ∀ a ∈ actions, 0 ≤ p a) :
    ∃ a ∈ actions, 1 / (n : Rat) ≤ p a := by
  classical
  have nonempty : actions.toFinset.Nonempty := by
    cases actions with
    | nil => simp at total
    | cons a rest => exact ⟨a, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
  obtain ⟨a, ha, largest⟩ := Finset.exists_max_image actions.toFinset p nonempty
  have member := List.mem_toFinset.mp ha
  have upper : (actions.map p).sum ≤ (actions.map (Function.const α (p a))).sum :=
    List.sum_le_sum fun b hb => largest b (List.mem_toFinset.mpr hb)
  rw [total, List.map_const, List.sum_replicate, nsmul_eq_mul] at upper
  have size : (actions.length : Rat) ≤ (n : Rat) := by exact_mod_cast length
  have nRat : (0 : Rat) < (n : Rat) := by exact_mod_cast npos
  refine ⟨a, member, (div_le_iff₀ nRat).mpr ?_⟩
  rw [mul_comm]
  exact upper.trans (mul_le_mul_of_nonneg_right size (nonnegative _ member))

theorem exists_large_payoff {α β : Type} (own : List α) (other : List β)
    (f : α → β → Rational) (p : β → Rat) (n : Nat) (npos : 0 < n) (size : other.length ≤ n)
    (prob : ∀ j ∈ other, 0 ≤ p j) (total : (other.map p).sum = 1)
    (nonnegative : ∀ i ∈ own, ∀ j ∈ other, 0 ≤ (f i j).toRat)
    (coverage : ∀ j ∈ other, ∃ i ∈ own, 1 ≤ (f i j).toRat) :
    ∃ i ∈ own, 1 / (n : Rat) ≤ tablePayoff other p (f i) := by
  obtain ⟨j, hj, heavy⟩ := exists_heavy_action other p n npos size total prob
  obtain ⟨i, hi, covers⟩ := coverage j hj
  have term := mul_le_mul_of_nonneg_left covers (prob j hj)
  rw [mul_one] at term
  refine ⟨i, hi, heavy.trans (term.trans (List.single_le_sum ?_ _ (List.mem_map.mpr ⟨j, hj, rfl⟩)))⟩
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  exact mul_nonneg (prob _ hq) (nonnegative _ hi _ hq)

theorem response_floors {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (npos : 0 < n) (rows : List Unit) (size : rows.length = n)
    {ε : Rat} {x : RowAction → Rat} {y : ColumnAction → Rat}
    (eq : SimulationEquilibrium level ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2 rows a b ε x y) :
    let parts := (List.range n).partition (selectedColumn level a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    (∃ i ∈ rs, 1 / (3 * (n : Rat)) ≤ tablePayoff cs y (leftPayoff level a i)) ∧
      ∃ j ∈ cs, 1 / (3 * (n : Rat)) ≤ tablePayoff rs x (rightPayoff b j) := by
  dsimp only
  let parts := (List.range n).partition (selectedColumn level a)
  have counts : parts.1.length + parts.2.length = n := by
    simpa only [parts, List.length_range] using partition_length (List.range n) (selectedColumn level a)
  have rsize : (rowActions parts.1 rows).length ≤ 3 * n := by rw [rowActions_length, size]; omega
  have csize : (columnActions parts.1 parts.2).length ≤ 3 * n := by rw [columnActions_length]; omega
  have hl := exists_large_payoff _ _ (leftPayoff level a) y (3 * n) (by omega) csize
    eq.rightNonnegative eq.rightSum (left_nonnegative source rows size) (left_coverage source.activeCoverage rows size)
  have hr := exists_large_payoff _ _ (rightPayoff b) x (3 * n) (by omega) rsize
    eq.leftNonnegative eq.leftSum (right_nonnegative source rows size) (right_coverage source.passiveCoverage rows size)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using And.intro hl hr

theorem encoded_large_witness {level : Level} {a b : PayoffMatrix} {n : Nat}
    (source : SourcePayoffs level n a b) (rows : List Unit) (size : rows.length = n) (y : ColumnAction → Rat)
    (nonnegative : ∀ c ∈ columnActions ((List.range n).partition (selectedColumn level a)).1
      ((List.range n).partition (selectedColumn level a)).2, 0 ≤ y c)
    {j : Nat} (member : j ∈ ((List.range n).partition (selectedColumn level a)).1) :
    let parts := (List.range n).partition (selectedColumn level a)
    ∃ i ∈ rowActions parts.1 rows,
      2 * y (.second j) ≤ tablePayoff (columnActions parts.1 parts.2) y (leftPayoff level a i) := by
  dsimp only
  let parts := (List.range n).partition (selectedColumn level a)
  obtain ⟨i, hi, entry⟩ := (selectedColumn_iff level a j).mp (partition_selected.mp member).2
  have hi' : i < rows.length := by rwa [size, ← source.leftLength]
  refine ⟨.original i, originalRow_mem _ _ hi', ?_⟩
  rw [original_rowPayoff]
  let contribution := fun k =>
    y (.first k) * (encodingPart level false (a.entry i k)).toRat +
      y (.second k) * (encodingPart level true (a.entry i k)).toRat
  have nonneg (k : Nat) (hk : k ∈ parts.1) : 0 ≤ contribution k := by
    obtain ⟨first, second, _⟩ := gadgetColumns_mem parts.1 parts.2 hk
    exact add_nonneg (mul_nonneg (nonnegative _ first) (encodingPart_bounds _ _ _).1)
      (mul_nonneg (nonnegative _ second) (encodingPart_bounds _ _ _).1)
  have largeBlock := List.single_le_sum
    (fun c hc => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; exact nonneg k hk)
    (contribution j) (List.mem_map.mpr ⟨j, member, rfl⟩)
  have free : 0 ≤ (parts.2.map (fun k => y (.original k) * (a.entry i k).toRat)).sum := by
    apply List.sum_nonneg
    rintro _ h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    exact mul_nonneg (nonnegative _ (originalColumn_mem _ _ hk))
      (active_untouched_bounds source (size ▸ hi') hk).1
  have block : 2 * y (.second j) ≤ contribution j := by
    have y2 := nonnegative _ (gadgetColumns_mem parts.1 parts.2 member).2.1
    unfold contribution
    rw [entry]
    cases level <;>
      norm_num [encodingPart, Level.large, Level.half, BimatrixStageOne.two,
        BimatrixStageOne.four, ReBimatrix.eight, Rational.zero, Rational.one, Rational.toRat_eq_div] <;> linarith
  exact block.trans (largeBlock.trans (le_add_of_nonneg_right free))

theorem reBimatrix_entry_values {m : PayoffMatrix} {n : Nat}
    (shape : ReBimatrix.MatrixShape n m) {i j : Nat} (hi : i < n) (hj : j < n) :
    ReBimatrix.SmallPayoff (m.entry i j) ∨ m.entry i j = ReBimatrix.eight := by
  have member : m.entry i j ∈ (List.range n).map (m.entry i) :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  rcases shape.1 i hi with ⟨small, _⟩ | ⟨large, _⟩
  · exact Or.inl (small _ member)
  · exact (large _ member).elim (fun zero => Or.inl (Or.inl zero)) Or.inr

theorem reBimatrix_coverage {m : PayoffMatrix} {n j : Nat}
    (shape : ReBimatrix.MatrixShape n m) (hj : j < n) :
    ∃ i < n, 1 ≤ (m.entry i j).toRat := by
  let values := (List.range n).map fun i => m.entry i j
  obtain ⟨q, hq, nonzero⟩ : ∃ q ∈ values, q.numerator ≠ 0 := by
    rcases shape.2 j hj with ⟨_, h, _⟩ | ⟨_, single, _⟩
    · obtain ⟨r, hr, nz⟩ := List.countP_pos_iff.mp (show 0 < ReBimatrix.nonzeroCount values from h)
      exact ⟨r, hr, bne_iff_ne.mp nz⟩
    · have high : 0 < values.countP (·.numerator == 8) := by rw [single]; decide
      obtain ⟨r, hr, large⟩ := List.countP_pos_iff.mp high
      exact ⟨r, hr, by rw [beq_iff_eq.mp large]; decide⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have inside := List.mem_range.mp hi
  refine ⟨i, inside, ?_⟩
  rcases reBimatrix_entry_values shape inside hj with (zero | one | two) | eight
  · exact (nonzero (by rw [zero]; rfl)).elim
  · norm_num [one]
  · norm_num [two, Rational.toRat_eq_div]
  · norm_num [eight, ReBimatrix.eight, Rational.toRat_eq_div]

theorem SourcePayoffs.ofReBimatrix {a b : PayoffMatrix} {n : Nat}
    (valid : a.valid n n = true)
    (leftShape : ReBimatrix.MatrixShape n a) (rightShape : ReBimatrix.MatrixShape n b) :
    SourcePayoffs .eight n a b := by
  refine ⟨?_, fun i hi j hj => reBimatrix_entry_values leftShape hi hj,
    ?_, fun j hj => reBimatrix_coverage leftShape hj, fun i hi => reBimatrix_coverage rightShape hi⟩
  · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp valid).1
  · intro j hj i hi
    rcases reBimatrix_entry_values rightShape hj hi with (zero | one | two) | eight
    · norm_num [zero]
    · norm_num [one]
    · norm_num [two, Rational.toRat_eq_div]
    · norm_num [eight, ReBimatrix.eight, Rational.toRat_eq_div]

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
