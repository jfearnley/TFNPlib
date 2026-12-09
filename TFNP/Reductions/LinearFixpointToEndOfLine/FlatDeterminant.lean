module

public import TFNP.Reductions.LinearFixpointToEndOfLine.ModularDeterminant

/-!
# Flat modular determinant recurrence

Keep a cached table of indexed entries. The row and column indices are
carried by a fixed list, independently of the evolving entry magnitudes.
-/

namespace TFNP.LinearSystem

open scoped Matrix BigOperators

@[expose] public section

abbrev Cell := Nat × Nat × Int

def lookupCell (source : List Cell) (i j : Nat) : Int :=
  match source.find? (fun cell => cell.1 == i && cell.2.1 == j) with
  | none => 0
  | some cell => cell.2.2

def sumDiagonal (positions : List Nat) (i : Nat) (before : List Cell) : Int :=
  positions.foldl (fun total k => if i < k then total + lookupCell before k k else total) 0

def sumProducts (positions : List Nat) (i j : Nat) (source before : List Cell) : Int :=
  positions.foldl (fun total k =>
    if i < k then total + lookupCell before i k * lookupCell source k j else total) 0

def signedMod (m : Nat) (value : Int) : Int :=
  let r := value.natAbs % (m + 1)
  if value < 0 then -Int.ofNat r else Int.ofNat r

def flatBirdStep (positions : List Nat) (m : Nat) (source before : List Cell) : List Cell :=
  positions.flatMap fun i =>
    let diagonal := -sumDiagonal positions i before
    positions.map fun j =>
      let value := diagonal * lookupCell source i j + sumProducts positions i j source before
      (i, j, signedMod m value)

def flatTick (positions : List Nat) (m : Nat) (source before : List Cell) (_ : Unit) : List Cell :=
  flatBirdStep positions m source before

def flatBirdFold (positions : List Nat) (m : Nat) (source start : List Cell) (ticks : List Unit) : List Cell :=
  ticks.foldl (flatTick positions m source) start


def flatTable (positions : List Nat) (f : Nat → Nat → Int) : List Cell :=
  positions.flatMap fun i => positions.map fun j => (i, j, f i j)

def flatDeterminant (input : Nat × (List Unit × MatrixTable Int)) : Int :=
  let (m, axes, source) := input
  let residue := match axes with
    | [] => 1
    | _ :: rest =>
      let positions := axes.zipIdx.map Prod.snd
      let start := flatTable positions (tableEntry source)
      let final := flatBirdFold positions m start start rest
      signedByLength rest (lookupCell final 0 0)
  symmetricResidue m residue

private theorem mem_flatTable {positions : List Nat} {f : Nat → Nat → Int} {i j : Nat} {a : Int} :
    (i, j, a) ∈ flatTable positions f ↔ i ∈ positions ∧ j ∈ positions ∧ a = f i j := by
  simp only [flatTable, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨row, hr, col, hc, rfl, rfl, rfl⟩
    exact ⟨hr, hc, rfl⟩
  · rintro ⟨hr, hc, rfl⟩
    exact ⟨i, hr, j, hc, rfl, rfl, rfl⟩

private theorem lookupCell_flatTable (positions : List Nat) (f : Nat → Nat → Int) (i j : Nat)
    (hi : i ∈ positions) (hj : j ∈ positions) :
    lookupCell (flatTable positions f) i j = f i j := by
  unfold lookupCell
  split
  · rename_i h
    have z := List.find?_eq_none.mp h (i, j, f i j) (mem_flatTable.mpr ⟨hi, hj, rfl⟩)
    simp at z
  · rename_i cell h
    rcases cell with ⟨row, col, value⟩
    have correct := (List.find?_eq_some_iff_append.mp h).1
    simp only [Bool.and_eq_true, beq_iff_eq] at correct
    obtain ⟨rfl, rfl⟩ := correct
    exact (mem_flatTable.mp (List.mem_of_find?_eq_some h)).2.2

private theorem selected_sum (positions : List Nat) (i : Nat) (f : Nat → Int) (start : Int) :
    positions.foldl (fun a k => if i < k then a + f k else a) start =
      start + (((positions.filter fun k => i < k).map f).sum) := by
  induction positions generalizing start with
  | nil => simp
  | cons k rest ih =>
    by_cases eligible : i < k <;>
      simp [List.foldl_cons, eligible, ih, add_assoc]

private theorem later_eq_filtered (n i : Nat) (hi : i < n) :
    (List.range n).filter (fun k => i < k) = laterColumns n i := by
  have rangeParts : List.range n = List.range (i + 1) ++ laterColumns n i := by
    rw [List.range_eq_range', List.range_eq_range', laterColumns, List.range'_eq_append_iff]
    exact ⟨i + 1, hi, rfl, by simp⟩
  have before : (List.range (i + 1)).filter (fun k => i < k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    have := List.mem_range.mp hk
    simp only [decide_eq_true_eq]
    omega
  have after : (laterColumns n i).filter (fun k => i < k) = laterColumns n i := by
    apply List.filter_eq_self.mpr
    intro k hk
    have := (List.mem_range'_1.mp hk).1
    change i + 1 ≤ k at this
    exact decide_eq_true (by omega)
  conv_lhs => rw [rangeParts]
  rw [List.filter_append, before, after, List.nil_append]

private theorem signedMod_cast (m : Nat) (x : Int) : (signedMod m x : ZMod (m+1)) = x := by
  unfold signedMod
  dsimp only
  split
  · rename_i neg
    change ((-((x.natAbs % (m + 1) : Nat) : Int) : Int) : ZMod (m + 1)) = _
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_mod,
      ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos neg.le, Int.cast_neg, neg_neg]
  · rename_i nonneg
    change (((x.natAbs % (m + 1) : Nat) : Int) : ZMod (m + 1)) = _
    rw [Int.cast_natCast, ZMod.natCast_mod, ← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.mp nonneg)]

private def Aligned (m n : Nat) (flat : List Cell) (dense : MatrixTable Int) : Prop :=
  ∀ i j, i < n → j < n → (lookupCell flat i j : ZMod (m+1)) = ((tableEntry dense i j : Int) : ZMod (m+1))

private theorem flatTable_aligned (m n : Nat) (dense : MatrixTable Int) :
    Aligned m n (flatTable (List.range n) (tableEntry dense)) dense := by
  intro i j hi hj
  rw [lookupCell_flatTable _ _ _ _ (List.mem_range.mpr hi) (List.mem_range.mpr hj)]

private theorem cast_sum (m : Nat) (f g : Nat → Int) (xs : List Nat)
    (align : ∀ k ∈ xs, (f k : ZMod (m+1)) = g k) :
    (((xs.map f).sum : Int) : ZMod (m+1)) = ((xs.map g).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    rw [align k List.mem_cons_self, ih (fun a ha => align a (List.mem_cons_of_mem _ ha))]

private theorem flatBirdStep_aligned (m n : Nat) (source before : List Cell)
    (dense denseBefore : MatrixTable Int) (sourceOk : Aligned m n source dense)
    (beforeOk : Aligned m n before denseBefore) :
    Aligned m n (flatBirdStep (List.range n) m source before) (birdStep n dense denseBefore) := by
  intro i j hi hj
  change (lookupCell (flatTable (List.range n) _) i j : ZMod (m+1)) = _
  rw [lookupCell_flatTable _ _ _ _ (List.mem_range.mpr hi) (List.mem_range.mpr hj), signedMod_cast,
    tableEntry_birdStep n dense denseBefore i j hi hj]
  have inside (k : Nat) (h : k ∈ laterColumns n i) : k < n := by
    rw [← later_eq_filtered n i hi, List.mem_filter] at h
    exact List.mem_range.mp h.1
  simp only [sumDiagonal, sumProducts, selected_sum, zero_add, later_eq_filtered n i hi,
    Int.cast_add, Int.cast_mul, Int.cast_neg]
  have diag := cast_sum m (fun k => lookupCell before k k) (fun k => tableEntry denseBefore k k)
    (laterColumns n i) (fun k h => beforeOk k k (inside k h) (inside k h))
  have products := cast_sum m (fun k => lookupCell before i k * lookupCell source k j)
    (fun k => tableEntry denseBefore i k * tableEntry dense k j) (laterColumns n i) (fun k h => by
      simp only [Int.cast_mul, beforeOk i k hi (inside k h), sourceOk k j (inside k h) hj])
  rw [sourceOk i j hi hj, diag, products]

private theorem flatBirdFold_aligned (m n : Nat) (source before : List Cell)
    (dense denseBefore : MatrixTable Int) (sourceOk : Aligned m n source dense)
    (beforeOk : Aligned m n before denseBefore) (ticks : List Unit) :
    Aligned m n (flatBirdFold (List.range n) m source before ticks) (birdSteps n dense ticks denseBefore) := by
  induction ticks generalizing before denseBefore with
  | nil => exact beforeOk
  | cons tick rest ih =>
    rw [flatBirdFold, List.foldl_cons, flatTick, birdSteps, ← flatBirdFold]
    exact ih _ _ (flatBirdStep_aligned m n source before dense denseBefore sourceOk beforeOk)

private theorem sign_aligned (m : Nat) (x y : Int) (ticks : List Unit)
    (same : (x : ZMod (m+1)) = y) :
    ((signedByLength ticks x : Int) : ZMod (m+1)) = ((signedByLength ticks y : Int) : ZMod (m+1)) := by
  induction ticks with
  | nil => exact same
  | cons tick rest ih => simp only [signedByLength, Int.cast_neg, ih]

theorem flatDeterminant_eq_det (modulus : Nat) (axes : List Unit) (source : MatrixTable Int)
    (small : 2 * ((tableMatrix axes.length source).det).natAbs < modulus + 1) :
    flatDeterminant (modulus, (axes, source)) = (tableMatrix axes.length source).det := by
  apply symmetricResidue_eq_of_cast _ _ _ _ small
  rw [← cachedDeterminant_eq_det axes source]
  cases axes with
  | nil => rfl
  | cons tick rest =>
    simp only [cachedDeterminant]
    apply sign_aligned
    rw [List.zipIdx_map_snd, ← List.range_eq_range', List.length_cons]
    let n := rest.length + 1
    let flat := flatTable (List.range n) (tableEntry source)
    exact flatBirdFold_aligned modulus n flat flat source source
      (flatTable_aligned modulus n source) (flatTable_aligned modulus n source) rest 0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)

end

end TFNP.LinearSystem
