module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness
import Mathlib.Tactic.Ring

/-!
# Materialized Bird recurrence for determinants

Store each matrix before the next iteration. The executable loop uses
ordinary lists indexed by the explicitly supplied dimension and computes
each diagonal sum once per row.

## References

Richard S. Bird, [A simple division-free algorithm for computing determinants](https://doi.org/10.1016/j.ipl.2011.08.006).
Correctness uses Mathlib's verified `BirdDet.Spec` recurrence.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

@[expose] public section

abbrev MatrixTable (R : Type) := List (List R)

def tableEntry [Zero R] (table : MatrixTable R) (i j : Nat) : R :=
  (((table[i]?).getD [])[j]?).getD 0

def tableMatrix [Zero R] (n : Nat) (table : MatrixTable R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => tableEntry table i.val j.val

def laterColumns (n i : Nat) : List Nat :=
  List.range' (i + 1) (n - (i + 1))

def birdStep [CommRing R] (n : Nat) (source before : MatrixTable R) : MatrixTable R :=
  let positions := List.range n
  positions.map fun i =>
    let later := laterColumns n i
    let diagonal := -(later.map fun k => tableEntry before k k).sum
    positions.map fun j =>
      diagonal * tableEntry source i j + (later.map fun k => tableEntry before i k * tableEntry source k j).sum

def birdSteps [CommRing R] (n : Nat) (source : MatrixTable R) : List Unit → MatrixTable R → MatrixTable R
  | [], before => before
  | _ :: remaining, before => birdSteps n source remaining (birdStep n source before)

def signedByLength [CommRing R] : List Unit → R → R
  | [], value => value
  | _ :: rest, value => -signedByLength rest value

/-- Evaluate the division-free recurrence with one materialized matrix per
round. The unary axis list supplies the square dimension. -/
def cachedDeterminant [CommRing R] : List Unit × MatrixTable R → R
  | ([], _) => 1
  | (_ :: rest, source) =>
    let answer := birdSteps (rest.length + 1) source rest source
    signedByLength rest (tableEntry answer 0 0)

private theorem rangeSum_eq {R : Type} [CommRing R] (n start : Nat) (f : Nat → R) :
    ((List.range' start (n - start)).map f).sum = BirdDet.sumFrom n start f := by
  induction start using BirdDet.sumFrom_induct n with
  | step start inside ih =>
    rw [show n - start = (n - (start + 1)) + 1 by omega, List.range'_succ, List.map_cons, List.sum_cons,
      BirdDet.sumFrom_step n start f inside, ih]
  | stop start outside =>
    rw [show n - start = 0 by omega, BirdDet.sumFrom_stop n start f outside]
    rfl

theorem tableEntry_birdStep [CommRing R] (n : Nat) (source before : MatrixTable R) (i j : Nat)
    (hi : i < n) (hj : j < n) :
    tableEntry (birdStep n source before) i j =
      -((laterColumns n i).map fun k => tableEntry before k k).sum * tableEntry source i j +
        ((laterColumns n i).map fun k => tableEntry before i k * tableEntry source k j).sum := by
  simp only [tableEntry, birdStep, List.getElem?_map, List.getElem?_range hi, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

private theorem sourceArray_get [CommRing R] (n : Nat) (source : MatrixTable R) (i j : Nat)
    (hi : i < n) (hj : j < n) :
    tableEntry source i j = BirdDet.get n (tableMatrix n source).toArray i j := by
  have restored := Matrix.ofArray_toArray (tableMatrix n source)
  rw [Matrix.ofArray_eq_of_getD] at restored
  simpa only [tableMatrix, Matrix.of_apply, BirdDet.get_eq] using (congrFun (congrFun restored (⟨i, hi⟩ : Fin n)) (⟨j, hj⟩ : Fin n)).symm

private theorem birdStep_simulates [CommRing R] (n : Nat) (source before : MatrixTable R)
    (F : Nat → Nat → R) (rel : ∀ i j, i < n → j < n → tableEntry before i j = F i j)
    (i j : Nat) (hi : i < n) (hj : j < n) :
    tableEntry (birdStep n source before) i j = BirdDet.stepEntry n (tableMatrix n source).toArray F i j := by
  have inside (k : Nat) (hk : k ∈ laterColumns n i) : k < n := by
    obtain ⟨_, h⟩ := List.mem_range'_1.mp hk
    unfold laterColumns at hk
    change k < i + 1 + (n - (i + 1)) at h
    omega
  have diagonal : (laterColumns n i).map (fun k => tableEntry before k k) =
      (laterColumns n i).map (fun k => F k k) :=
    List.map_congr_left (fun k hk => rel k k (inside k hk) (inside k hk))
  have products : (laterColumns n i).map (fun k => tableEntry before i k * tableEntry source k j) =
      (laterColumns n i).map (fun k => F i k * BirdDet.get n (tableMatrix n source).toArray k j) := by
    apply List.map_congr_left
    intro k hk
    rw [rel i k hi (inside k hk), sourceArray_get n source k j (inside k hk) hj]
  rw [tableEntry_birdStep n source before i j hi hj, diagonal, products, sourceArray_get n source i j hi hj,
    BirdDet.stepEntry_eq, laterColumns, rangeSum_eq, rangeSum_eq]

theorem birdSteps_simulate [CommRing R] (n : Nat) (source before : MatrixTable R)
    (ticks : List Unit) (F : Nat → Nat → R)
    (rel : ∀ i j, i < n → j < n → tableEntry before i j = F i j) :
    ∀ i j, i < n → j < n →
      tableEntry (birdSteps n source ticks before) i j =
        ((BirdDet.stepEntry n (tableMatrix n source).toArray)^[ticks.length] F) i j := by
  induction ticks generalizing before F with
  | nil => exact rel
  | cons tick rest ih =>
    rw [birdSteps, List.length_cons, Function.iterate_succ_apply]
    exact ih _ _ (birdStep_simulates n source before F rel)

private theorem signedByLength_eq [CommRing R] (ticks : List Unit) (x : R) :
    signedByLength ticks x = (-1 : R)^ticks.length * x := by
  induction ticks with
  | nil => simp [signedByLength]
  | cons tick rest ih => simp [signedByLength, ih, pow_succ]

theorem cachedDeterminant_eq_det [CommRing R] (axes : List Unit) (table : MatrixTable R) :
    cachedDeterminant (axes, table) = (tableMatrix axes.length table).det := by
  cases axes with
  | nil => simp [cachedDeterminant]
  | cons a rest =>
    cases a
    let n := rest.length + 1
    let arr := (tableMatrix n table).toArray
    have shape : arr.size = n * n := Matrix.size_toArray _
    have determinant := BirdDet.det_eq_birdDet arr shape
    rw [show Matrix.ofArray arr shape = tableMatrix n table from Matrix.ofArray_toArray _] at determinant
    change cachedDeterminant (() :: rest, table) = (tableMatrix n table).det
    rw [determinant, BirdDet.birdDet_eq n rest.length arr rfl]
    simp only [cachedDeterminant, signedByLength_eq]
    rw [birdSteps_simulate n table table rest (BirdDet.get n arr) (sourceArray_get n table) 0 0
      (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)]

end

end TFNP.LinearSystem
