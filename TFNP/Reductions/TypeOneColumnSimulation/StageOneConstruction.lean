import TFNP.Reductions.TypeOneColumnSimulation.StageOneShape

/-!
# The two level-eight passes

Simulate the row player and then the column player. The matrix of the
second player retains its restricted shape through the first pass. The
first player's new stage-one shape and coverage survive the second pass.
The tolerance is assigned by the reduction using the target action count.
-/

namespace TFNP.TypeOneColumnSimulation

open Polymatrix

def stageOneGame (g : Game) : Game :=
  simulatePlayer .eight true (simulatePlayer .eight false g)

private theorem perPass_size (level : Level) (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) :
    let g := simulate level rows columns a b
    (columns.length ≤ g.actionCount 0 ∧ g.actionCount 0 ≤ 3 * columns.length) ∧
      (columns.length ≤ g.actionCount 1 ∧ g.actionCount 1 ≤ 3 * columns.length) := by
  dsimp only
  have count : ((List.range columns.length).partition (selectedColumn level a)).1.length ≤ columns.length := by
    simp only [List.partition_eq_filter_filter]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  obtain ⟨left, right⟩ := simulate_actionCount level rows columns a b
  rw [left, right, size]
  omega

/-- Two level-eight passes leave between `n` and `9n` actions per
player. The bound uses the original and final action counts only. -/
theorem stageOneGame_size (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) :
    let g := stageOneGame ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    columns.length ≤ g.actionCount 0 ∧ g.actionCount 0 ≤ 9 * columns.length ∧
      g.actionCount 0 = g.actionCount 1 := by
  let parts₁ := (List.range columns.length).partition (selectedColumn .eight a)
  let rs₁ := rowActions parts₁.1 rows
  let cs₁ := columnActions parts₁.1 parts₁.2
  let rows₁ := rs₁.map (fun _ => ())
  let cols₁ := cs₁.map (fun _ => ())
  let a₁ := rs₁.map fun i => cs₁.map (leftPayoff .eight a i)
  let b₁ := cs₁.map fun j => rs₁.map (rightPayoff b j)
  have size₁ : cols₁.length = rows₁.length := by
    change (simulate .eight rows columns a b).actionCount 1 =
      (simulate .eight rows columns a b).actionCount 0
    obtain ⟨left, right⟩ := simulate_actionCount .eight rows columns a b
    rw [left, right, size]
  have first : columns.length ≤ rows₁.length ∧ rows₁.length ≤ 3 * columns.length :=
    (perPass_size .eight rows columns a b size).1
  have second := (perPass_size .eight cols₁ rows₁ b₁ a₁ size₁).2
  change columns.length ≤ (simulate .eight cols₁ rows₁ b₁ a₁).actionCount 1 ∧
    (simulate .eight cols₁ rows₁ b₁ a₁).actionCount 1 ≤ 9 * columns.length ∧
    (simulate .eight cols₁ rows₁ b₁ a₁).actionCount 1 =
      (simulate .eight cols₁ rows₁ b₁ a₁).actionCount 0
  refine ⟨first.1.trans second.1, by omega, ?_⟩
  obtain ⟨left, right⟩ := simulate_actionCount .eight cols₁ rows₁ b₁ a₁
  rw [left, right, size₁]

set_option maxHeartbeats 1500000 in
private theorem stageOneGame_wellFormed_of_matrices (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) (rowPos : 0 < rows.length)
    (validA : a.valid rows.length columns.length = true)
    (validB : b.valid columns.length rows.length = true)
    (shapeA : ReBimatrix.MatrixShape columns.length a) (shapeB : ReBimatrix.MatrixShape columns.length b)
    (accuracy : Nat → Rat) (δ : Rational) (δValid : δ.valid = true)
    (δEq : δ.toRat = accuracy ((⟨stageOneGame ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩, δ⟩ :
      BimatrixNash.Data).actionCount)) :
    BimatrixStageOne.WellFormed accuracy ⟨stageOneGame ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩, δ⟩ := by
  let parts₁ := (List.range columns.length).partition (selectedColumn .eight a)
  let rs₁ := rowActions parts₁.1 rows
  let cs₁ := columnActions parts₁.1 parts₁.2
  let rows₁ := rs₁.map (fun _ => ())
  let cols₁ := cs₁.map (fun _ => ())
  let a₁ : PayoffMatrix := rs₁.map fun i => cs₁.map (leftPayoff .eight a i)
  let b₁ : PayoffMatrix := cs₁.map fun j => rs₁.map (rightPayoff b j)
  have validA₁ : a₁.valid rows₁.length cols₁.length = true := by
    simpa only [rows₁, cols₁, List.length_map] using
      table_valid rs₁ cs₁ _ (leftPayoff_valid .eight a _ _ validA)
  have validB₁ : b₁.valid cols₁.length rows₁.length = true := by
    simpa only [rows₁, cols₁, List.length_map] using
      table_valid cs₁ rs₁ _ (rightPayoff_valid b _ _ validB)
  have size₁ : rows₁.length = cols₁.length := by
    change (simulate .eight rows columns a b).actionCount 0 =
      (simulate .eight rows columns a b).actionCount 1
    obtain ⟨left, right⟩ := simulate_actionCount .eight rows columns a b
    rw [left, right, size]
  have rowPos₁ : 0 < rows₁.length := by
    change 0 < (simulate .eight rows columns a b).actionCount 0
    rw [(simulate_actionCount .eight rows columns a b).1]
    omega
  have colPos₁ : 0 < cols₁.length := size₁ ▸ rowPos₁
  have shapeA₁ : BimatrixStageOne.CoveredMatrix rows₁.length a₁ := by
    simpa only [rows₁, List.length_map] using active_stageOne rows columns a size validA shapeA
  have shapeB₁ : ReBimatrix.MatrixShape rows₁.length b₁ := by
    rw [size₁]
    simpa only [cols₁, List.length_map] using passive_reBimatrix .eight rows columns a b size validB shapeB
  let parts₂ := (List.range rows₁.length).partition (selectedColumn .eight b₁)
  let rs₂ := rowActions parts₂.1 cols₁
  let cs₂ := columnActions parts₂.1 parts₂.2
  let rows₂ := cs₂.map (fun _ => ())
  let cols₂ := rs₂.map (fun _ => ())
  let a₂ : PayoffMatrix := cs₂.map fun i => rs₂.map (rightPayoff a₁ i)
  let b₂ : PayoffMatrix := rs₂.map fun j => cs₂.map (leftPayoff .eight b₁ j)
  let edge : Edge := ⟨0, 1, a₂, b₂⟩
  let g : Game := ⟨[rows₂, cols₂], [edge]⟩
  have size₂ : cols₂.length = rows₂.length := by
    change (simulate .eight cols₁ rows₁ b₁ a₁).actionCount 0 =
      (simulate .eight cols₁ rows₁ b₁ a₁).actionCount 1
    obtain ⟨left, right⟩ := simulate_actionCount .eight cols₁ rows₁ b₁ a₁
    rw [left, right, size₁]
  have validA₂ : a₂.valid rows₂.length cols₂.length = true := by
    simpa only [rows₂, cols₂, List.length_map] using
      table_valid cs₂ rs₂ _ (rightPayoff_valid a₁ _ _ validA₁)
  have validB₂ : b₂.valid cols₂.length rows₂.length = true := by
    simpa only [rows₂, cols₂, List.length_map] using
      table_valid rs₂ cs₂ _ (leftPayoff_valid .eight b₁ _ _ validB₁)
  have colPos₂ : 0 < cols₂.length := by
    change 0 < (simulate .eight cols₁ rows₁ b₁ a₁).actionCount 0
    rw [(simulate_actionCount .eight cols₁ rows₁ b₁ a₁).1]
    omega
  have rowPos₂ : 0 < rows₂.length := size₂ ▸ colPos₂
  have shapeA₂ : BimatrixStageOne.CoveredMatrix rows₂.length a₂ := by
    simpa only [rows₂, List.length_map] using
      passive_stageOne .eight cols₁ rows₁ b₁ a₁ size₁.symm validA₁ shapeA₁
  have shapeB₂ : BimatrixStageOne.CoveredMatrix rows₂.length b₂ := by
    rw [← size₂]
    simpa only [cols₂, List.length_map] using
      active_stageOne cols₁ rows₁ b₁ size₁.symm validB₁ shapeB₁
  change BimatrixStageOne.WellFormed accuracy ⟨g, δ⟩
  refine ⟨⟨?_, ⟨rfl, edge, rfl, rfl, rfl⟩, δValid, δEq⟩, size₂.symm, ?_⟩
  · simp [g, edge, Game.valid, Edge.valid, Game.actionCount, validA₂, validB₂, rowPos₂, colPos₂]
  · intro e he
    change e ∈ [edge] at he
    obtain rfl := List.mem_singleton.mp he
    have count : (⟨g, δ⟩ : BimatrixNash.Data).actionCount = rows₂.length := by
      change max rows₂.length cols₂.length = rows₂.length
      rw [size₂, max_self]
    rw [count]
    exact ⟨shapeA₂, shapeB₂⟩

/-- Assigning any valid rational representation of the target tolerance
to the two-pass output gives a legal stage-one instance. -/
theorem stageOneGame_wellFormed {sourceAccuracy : Nat → Rat}
    (x : ReBimatrix.Instance sourceAccuracy) (accuracy : Nat → Rat) (δ : Rational) (δValid : δ.valid = true)
    (δEq : δ.toRat = accuracy ((⟨stageOneGame x.val.game, δ⟩ : BimatrixNash.Data).actionCount)) :
    BimatrixStageOne.WellFormed accuracy ⟨stageOneGame x.val.game, δ⟩ := by
  obtain ⟨⟨⟨actions, edges⟩, inputTolerance⟩, wellFormed⟩ := x
  obtain ⟨valid, two, e, edgesEq, leftEq, rightEq⟩ := And.intro wellFormed.1.1 wellFormed.1.2.1
  change actions.length = 2 at two
  change edges = [e] at edgesEq
  obtain ⟨rows, columns, rfl⟩ := List.length_eq_two.mp two
  subst edges
  obtain ⟨left, right, a, b⟩ := e
  change left = 0 at leftEq
  change right = 1 at rightEq
  subst left
  subst right
  have data : 0 < rows.length ∧ 0 < columns.length ∧
      a.valid rows.length columns.length = true ∧ b.valid columns.length rows.length = true := by
    simpa [Game.valid, Edge.valid, Game.actionCount, and_assoc] using valid
  have size : rows.length = columns.length := wellFormed.2.1
  have shapes := wellFormed.2.2 ⟨0, 1, a, b⟩ (by simp)
  have count : (⟨⟨[rows, columns], [⟨0, 1, a, b⟩]⟩, inputTolerance⟩ : BimatrixNash.Data).actionCount =
      columns.length := by
    change max rows.length columns.length = columns.length
    rw [size, max_self]
  rw [count] at shapes
  exact stageOneGame_wellFormed_of_matrices rows columns a b size data.1 data.2.2.1
    data.2.2.2 shapes.1 shapes.2 accuracy δ δValid δEq

end TFNP.TypeOneColumnSimulation
