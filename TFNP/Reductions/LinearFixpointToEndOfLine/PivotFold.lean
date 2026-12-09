module

public import TFNP.Reductions.LinearFixpointToEndOfLine.PivotSearch

/-!
# Materialized pivot selection

Keep the chosen pivots and memoize whether they already form a maximal
minor. Subsequent fuel steps leave a completed search unchanged.
-/

namespace TFNP.LinearSystem

@[expose] public section

abbrev PivotState := Bool × List Pivot

def pivotAccept (modulus : Nat) (source : MatrixTable Int) (limit : Nat) (pivots : List Pivot) : Bool :=
  pivots.length ≤ limit && pivotDeterminant modulus source pivots != 0

def pivotTick (modulus : Nat) (source : MatrixTable Int) (candidates : List Pivot)
    (state : PivotState) (_ : Unit) : PivotState :=
  if state.1 then state
  else
    match candidates.find? (fun p => pivotDeterminant modulus source (state.2 ++ [p]) != 0) with
    | none => (true, state.2)
    | some p => (false, state.2 ++ [p])

abbrev PivotRequest := Nat × MatrixTable Int × List Pivot × List Unit

def preparePivotSearch (input : Nat × MatrixTable Int × List Nat × List Unit) : PivotRequest :=
  let (modulus, source, active, columns) := input
  let indices := columns.zipIdx.map Prod.snd
  let candidates := active.flatMap fun row => indices.map fun col => (row, col)
  (modulus, source, candidates, () :: columns)

def preparedPivotSearch (input : PivotRequest) : List Pivot :=
  let (modulus, source, candidates, ticks) := input
  (ticks.foldl (pivotTick modulus source candidates) (false, [])).2

def selectPivotsFold (input : Nat × MatrixTable Int × List Nat × List Unit) : List Pivot :=
  preparedPivotSearch (preparePivotSearch input)

private theorem fold_done (modulus : Nat) (source : MatrixTable Int)
    (candidates : List Pivot) (pivots : List Pivot) (ticks : List Unit) :
    ticks.foldl (pivotTick modulus source candidates) (true, pivots) = (true, pivots) := by
  induction ticks with
  | nil => rfl
  | cons tick rest ih =>
    rw [List.foldl_cons]
    exact ih

theorem pivotFold_eq_extendPivots (modulus : Nat) (source : MatrixTable Int) (limit : Nat)
    (candidates : List Pivot) (pivots : List Pivot) (ticks : List Unit)
    (within : pivots.length + ticks.length ≤ limit) :
    (ticks.foldl (pivotTick modulus source candidates) (false, pivots)).2 =
      extendPivots (pivotAccept modulus source limit) candidates ticks pivots := by
  induction ticks generalizing pivots with
  | nil => rfl
  | cons tick rest ih =>
    have small (p : Pivot) : (pivots ++ [p]).length ≤ limit := by
      simp only [List.length_cons] at within
      simp only [List.length_append, List.length_singleton]
      omega
    have accepts (p : Pivot) : pivotAccept modulus source limit (pivots ++ [p]) =
        (pivotDeterminant modulus source (pivots ++ [p]) != 0) := by
      simp only [pivotAccept, decide_eq_true (small p), Bool.true_and]
    rw [List.foldl_cons, extendPivots]
    simp only [accepts]
    cases found : candidates.find? (fun p => pivotDeterminant modulus source (pivots ++ [p]) != 0) with
    | none =>
      have tick_eq : pivotTick modulus source candidates (false, pivots) tick = (true, pivots) := by
        simp only [pivotTick, Bool.false_eq_true, ↓reduceIte, found]
      rw [tick_eq, fold_done]
    | some p =>
      have tick_eq : pivotTick modulus source candidates (false, pivots) tick = (false, pivots ++ [p]) := by
        simp only [pivotTick, Bool.false_eq_true, ↓reduceIte, found]
      rw [tick_eq, ih]
      simp only [List.length_append, List.length_cons, List.length_nil] at *
      omega

theorem selectPivotsFold_eq (modulus : Nat) (source : MatrixTable Int) (active : List Nat)
    (columns : List Unit) :
    selectPivotsFold (modulus, source, active, columns) = selectPivots modulus source active columns := by
  unfold selectPivotsFold preparedPivotSearch preparePivotSearch selectPivots
  dsimp only
  rw [pivotFold_eq_extendPivots (limit := columns.length + 1)]
  · rfl
  · simp

end

end TFNP.LinearSystem
