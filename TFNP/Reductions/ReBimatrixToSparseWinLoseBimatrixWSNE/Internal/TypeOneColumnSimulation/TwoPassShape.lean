import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneShape

/-!
# Two passes of type-one simulation

A shape conversion for the active matrix and preservation rules for
the passive matrix establish the shape of the whole two-pass output.
This applies to both payoff levels.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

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

/-- Two type-one passes leave between `n` and `9n` actions per
player. The bound uses the original and final action counts only. -/
theorem twoPass_size (level : Level) (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) :
    let g := simulatePlayer level true (simulatePlayer level false ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩)
    columns.length ≤ g.actionCount 0 ∧ g.actionCount 0 ≤ 9 * columns.length ∧
      g.actionCount 0 = g.actionCount 1 := by
  let parts₁ := (List.range columns.length).partition (selectedColumn level a)
  let rs₁ := rowActions parts₁.1 rows
  let cs₁ := columnActions parts₁.1 parts₁.2
  let rows₁ := rs₁.map (fun _ => ())
  let cols₁ := cs₁.map (fun _ => ())
  let a₁ := rs₁.map fun i => cs₁.map (leftPayoff level a i)
  let b₁ := cs₁.map fun j => rs₁.map (rightPayoff b j)
  have size₁ : cols₁.length = rows₁.length := by
    change (simulate level rows columns a b).actionCount 1 =
      (simulate level rows columns a b).actionCount 0
    obtain ⟨left, right⟩ := simulate_actionCount level rows columns a b
    rw [left, right, size]
  have first : columns.length ≤ rows₁.length ∧ rows₁.length ≤ 3 * columns.length :=
    (perPass_size level rows columns a b size).1
  have second := (perPass_size level cols₁ rows₁ b₁ a₁ size₁).2
  change columns.length ≤ (simulate level cols₁ rows₁ b₁ a₁).actionCount 1 ∧
    (simulate level cols₁ rows₁ b₁ a₁).actionCount 1 ≤ 9 * columns.length ∧
    (simulate level cols₁ rows₁ b₁ a₁).actionCount 1 =
      (simulate level cols₁ rows₁ b₁ a₁).actionCount 0
  refine ⟨first.1.trans second.1, by omega, ?_⟩
  obtain ⟨left, right⟩ := simulate_actionCount level cols₁ rows₁ b₁ a₁
  rw [left, right, size₁]

/-- A matrix predicate is preserved when the other player is simulated. -/
def PreservesPassive (level : Level) (P : Nat → PayoffMatrix → Prop) : Prop :=
  ∀ (rows columns : List Unit) (a b : PayoffMatrix),
    rows.length = columns.length → b.valid columns.length rows.length = true → P columns.length b →
    let parts := (List.range columns.length).partition (selectedColumn level a)
    let rs := rowActions parts.1 rows
    let cs := columnActions parts.1 parts.2
    P cs.length (cs.map fun j => rs.map (rightPayoff b j))

set_option maxHeartbeats 1500000 in
theorem twoPass_shape (level : Level) (P Q : Nat → PayoffMatrix → Prop)
    (active : ∀ (rows columns : List Unit) (a : PayoffMatrix),
      rows.length = columns.length → a.valid rows.length columns.length = true → P columns.length a →
      let parts := (List.range columns.length).partition (selectedColumn level a)
      let rs := rowActions parts.1 rows
      let cs := columnActions parts.1 parts.2
      Q rs.length (rs.map fun i => cs.map (leftPayoff level a i)))
    (passiveInput : PreservesPassive level P) (passiveOutput : PreservesPassive level Q)
    (rows columns : List Unit) (a b : PayoffMatrix)
    (size : rows.length = columns.length) (rowPos : 0 < rows.length)
    (validA : a.valid rows.length columns.length = true)
    (validB : b.valid columns.length rows.length = true)
    (shapeA : P columns.length a) (shapeB : P columns.length b) :
    let g := simulatePlayer level true (simulatePlayer level false ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩)
    g.valid = true ∧ BimatrixNash.IsBimatrix g ∧ g.actionCount 0 = g.actionCount 1 ∧
      ∀ e ∈ g.edges, Q (max (g.actionCount 0) (g.actionCount 1)) e.leftPayoff ∧
        Q (max (g.actionCount 0) (g.actionCount 1)) e.rightPayoff := by
  let parts₁ := (List.range columns.length).partition (selectedColumn level a)
  let rs₁ := rowActions parts₁.1 rows
  let cs₁ := columnActions parts₁.1 parts₁.2
  let rows₁ := rs₁.map (fun _ => ())
  let cols₁ := cs₁.map (fun _ => ())
  let a₁ : PayoffMatrix := rs₁.map fun i => cs₁.map (leftPayoff level a i)
  let b₁ : PayoffMatrix := cs₁.map fun j => rs₁.map (rightPayoff b j)
  have validA₁ : a₁.valid rows₁.length cols₁.length = true := by
    simpa only [rows₁, cols₁, List.length_map] using
      table_valid rs₁ cs₁ _ (leftPayoff_valid level a _ _ validA)
  have validB₁ : b₁.valid cols₁.length rows₁.length = true := by
    simpa only [rows₁, cols₁, List.length_map] using
      table_valid cs₁ rs₁ _ (rightPayoff_valid b _ _ validB)
  have size₁ : rows₁.length = cols₁.length := by
    change (simulate level rows columns a b).actionCount 0 =
      (simulate level rows columns a b).actionCount 1
    obtain ⟨left, right⟩ := simulate_actionCount level rows columns a b
    rw [left, right, size]
  have rowPos₁ : 0 < rows₁.length := by
    change 0 < (simulate level rows columns a b).actionCount 0
    rw [(simulate_actionCount level rows columns a b).1]
    omega
  have colPos₁ : 0 < cols₁.length := size₁ ▸ rowPos₁
  have shapeA₁ : Q rows₁.length a₁ := by
    simpa only [rows₁, List.length_map] using active rows columns a size validA shapeA
  have shapeB₁ : P rows₁.length b₁ := by
    rw [size₁]
    simpa only [cols₁, List.length_map] using passiveInput rows columns a b size validB shapeB
  let parts₂ := (List.range rows₁.length).partition (selectedColumn level b₁)
  let rs₂ := rowActions parts₂.1 cols₁
  let cs₂ := columnActions parts₂.1 parts₂.2
  let rows₂ := cs₂.map (fun _ => ())
  let cols₂ := rs₂.map (fun _ => ())
  let a₂ : PayoffMatrix := cs₂.map fun i => rs₂.map (rightPayoff a₁ i)
  let b₂ : PayoffMatrix := rs₂.map fun j => cs₂.map (leftPayoff level b₁ j)
  let edge : Edge := ⟨0, 1, a₂, b₂⟩
  let g : Game := ⟨[rows₂, cols₂], [edge]⟩
  have size₂ : cols₂.length = rows₂.length := by
    change (simulate level cols₁ rows₁ b₁ a₁).actionCount 0 =
      (simulate level cols₁ rows₁ b₁ a₁).actionCount 1
    obtain ⟨left, right⟩ := simulate_actionCount level cols₁ rows₁ b₁ a₁
    rw [left, right, size₁]
  have validA₂ : a₂.valid rows₂.length cols₂.length = true := by
    simpa only [rows₂, cols₂, List.length_map] using
      table_valid cs₂ rs₂ _ (rightPayoff_valid a₁ _ _ validA₁)
  have validB₂ : b₂.valid cols₂.length rows₂.length = true := by
    simpa only [rows₂, cols₂, List.length_map] using
      table_valid rs₂ cs₂ _ (leftPayoff_valid level b₁ _ _ validB₁)
  have colPos₂ : 0 < cols₂.length := by
    change 0 < (simulate level cols₁ rows₁ b₁ a₁).actionCount 0
    rw [(simulate_actionCount level cols₁ rows₁ b₁ a₁).1]
    omega
  have rowPos₂ : 0 < rows₂.length := size₂ ▸ colPos₂
  have shapeA₂ : Q rows₂.length a₂ := by
    simpa only [rows₂, List.length_map] using
      passiveOutput cols₁ rows₁ b₁ a₁ size₁.symm validA₁ shapeA₁
  have shapeB₂ : Q rows₂.length b₂ := by
    rw [← size₂]
    simpa only [cols₂, List.length_map] using
      active cols₁ rows₁ b₁ size₁.symm validB₁ shapeB₁
  change g.valid = true ∧ BimatrixNash.IsBimatrix g ∧ g.actionCount 0 = g.actionCount 1 ∧
    ∀ e ∈ g.edges, Q (max (g.actionCount 0) (g.actionCount 1)) e.leftPayoff ∧
      Q (max (g.actionCount 0) (g.actionCount 1)) e.rightPayoff
  refine ⟨?_, ⟨rfl, edge, rfl, rfl, rfl⟩, size₂.symm, ?_⟩
  · simp [g, edge, Game.valid, Edge.valid, Game.actionCount, validA₂, validB₂, rowPos₂, colPos₂]
  · intro e he
    change e ∈ [edge] at he
    obtain rfl := List.mem_singleton.mp he
    have count : max (g.actionCount 0) (g.actionCount 1) = rows₂.length := by
      change max rows₂.length cols₂.length = rows₂.length
      rw [size₂, max_self]
    rw [count]
    exact ⟨shapeA₂, shapeB₂⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
