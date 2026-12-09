import TFNP.Reductions.LinearFixpointToEndOfLine.PivotFold
import PTime.Compile

/-!
# Scanning pivot candidates with a single loop

Each round tests its candidate pairs in order. A delimiter records
the first successful pair, if any. The loop caches both that choice
and whether a maximal minor has already been found.
-/

namespace TFNP.LinearSystem

abbrev PivotScan := PivotState × Option Pivot

def scanPivot (modulus : Nat) (source : MatrixTable Int) (state : PivotScan)
    (task : Option Pivot) : PivotScan :=
  if state.1.1 then state
  else
    match task with
    | none =>
      match state.2 with
      | none => ((true,state.1.2),none)
      | some pivot => ((false,state.1.2 ++ [pivot]),none)
    | some candidate =>
      if state.2.isSome then state
      else if pivotDeterminant modulus source (state.1.2 ++ [candidate]) != 0 then
        (state.1,some candidate)
      else state

def pivotTasks (candidates : List Pivot) (rounds : List Unit) : List (Option Pivot) :=
  let scan := candidates.map some ++ [none]
  rounds.flatMap (fun _ => scan)

def scheduledPivotSearch (input : PivotRequest) : List Pivot :=
  let (modulus,source,candidates,rounds) := input
  ((pivotTasks candidates rounds).foldl (scanPivot modulus source) ((false,[]),none)).1.2

private theorem scanPivot_closed (modulus : Nat) (source : MatrixTable Int)
    (state : PivotScan) (halted : state.1.1 = true) (tasks : List (Option Pivot)) :
    tasks.foldl (scanPivot modulus source) state = state := by
  induction tasks with
  | nil => rfl
  | cons task later ih =>
    rw [List.foldl_cons]
    simpa only [scanPivot,halted,↓reduceIte] using ih

private theorem scanPivot_finishedCandidate (modulus : Nat) (source : MatrixTable Int)
    (pivots : List Pivot) (choice : Pivot) (candidates : List Pivot) :
    (candidates.map some).foldl (scanPivot modulus source) ((false,pivots),some choice) =
      ((false,pivots),some choice) := by
  induction candidates with
  | nil => rfl
  | cons p later ih =>
    rw [List.map_cons,List.foldl_cons]
    exact ih

private theorem scanPivot_find (modulus : Nat) (source : MatrixTable Int)
    (pivots : List Pivot) (candidates : List Pivot) :
    (candidates.map some).foldl (scanPivot modulus source) ((false,pivots),none) =
      ((false,pivots),candidates.find? (fun p => pivotDeterminant modulus source (pivots ++ [p]) != 0)) := by
  induction candidates with
  | nil => rfl
  | cons p later ih =>
    simp only [List.map_cons,List.foldl_cons,scanPivot,List.find?_cons,Option.isSome_none,
      Bool.false_eq_true,↓reduceIte]
    cases successful : (pivotDeterminant modulus source (pivots ++ [p]) != 0)
    · simpa only [successful,Bool.false_eq_true,↓reduceIte] using ih
    · simpa only [successful,↓reduceIte] using scanPivot_finishedCandidate modulus source pivots p later

theorem scanPivot_round (modulus : Nat) (source : MatrixTable Int) (candidates : List Pivot)
    (state : PivotState) :
    (candidates.map some ++ [none]).foldl (scanPivot modulus source) (state,none) =
      (pivotTick modulus source candidates state (),none) := by
  rcases state with ⟨closed,pivots⟩
  cases closed with
  | false =>
    rw [List.foldl_append,scanPivot_find]
    simp only [List.foldl_cons,List.foldl_nil,scanPivot,pivotTick,Bool.false_eq_true,↓reduceIte]
    cases selected : candidates.find? (fun p => pivotDeterminant modulus source (pivots ++ [p]) != 0) <;> rfl
  | true =>
    rw [scanPivot_closed _ _ _ rfl]
    rfl

theorem pivotTasks_fold (modulus : Nat) (source : MatrixTable Int) (candidates : List Pivot)
    (rounds : List Unit) (state : PivotState) :
    (pivotTasks candidates rounds).foldl (scanPivot modulus source) (state,none) =
      (rounds.foldl (pivotTick modulus source candidates) state,none) := by
  induction rounds generalizing state with
  | nil => rfl
  | cons tick later ih =>
    cases tick
    simp only [pivotTasks,List.flatMap_cons]
    rw [List.foldl_append, scanPivot_round, List.foldl_cons]
    exact ih _

theorem scheduledPivotSearch_eq (input : PivotRequest) :
    scheduledPivotSearch input = preparedPivotSearch input := by
  rcases input with ⟨modulus,source,candidates,rounds⟩
  simp only [scheduledPivotSearch,preparedPivotSearch,pivotTasks_fold]

end TFNP.LinearSystem
