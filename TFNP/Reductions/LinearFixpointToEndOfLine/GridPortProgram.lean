import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyMoves

/-!
# Port scores on ordinary lists

Color labels and step positions are read by index. The sign of a
valid facet is the product of orientation, omission, and color-order
signs. Each sign is evaluated by inversion parity.
-/

namespace TFNP.Kuhn

private theorem range_as_finRange (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro k left right
    simp only [List.getElem_range, List.getElem_map, List.getElem_finRange]
    rfl

private def minusParity (n : Nat) : Int := if n % 2 == 0 then 1 else -1

private theorem minusParity_eq (n : Nat) : minusParity n = (-1 : Int)^n := by
  have form : n = 2*(n/2) + n%2 := by omega
  nth_rw 2 [form]
  rw [pow_add, pow_mul]
  have square : (-1 : Int)^2 = 1 := by decide
  rw [square, one_pow, one_mul]
  have bound : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases bound with h | h <;> simp [minusParity, h]

private def negativeSigns (xs : List Bool) : Int :=
  minusParity ((xs.filter id).length)

private theorem minusParity_add (n m : Nat) :
    minusParity (n+m) = minusParity n * minusParity m := by
  rw [minusParity_eq, minusParity_eq, minusParity_eq, pow_add]

private theorem negativeSigns_append (xs ys : List Bool) :
    negativeSigns (xs++ys) = negativeSigns xs * negativeSigns ys := by
  simp only [negativeSigns, List.filter_append, List.length_append, minusParity_add]

private theorem negativeSigns_single (x : Bool) :
    negativeSigns [x] = if x then -1 else 1 := by cases x <;> decide

private theorem negativeSigns_prod (xs : List Bool) :
    negativeSigns xs = (xs.map fun x => (if x then -1 else 1 : Int)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change negativeSigns ([x] ++ xs) = _
    rw [negativeSigns_append, negativeSigns_single, ih, List.map_cons, List.prod_cons]

private def gradeSign (n : Nat) : Int :=
  negativeSigns ((List.range n).map fun k => (k+1)%2 == 1)

private theorem gradeSign_eq (n : Nat) : gradeSign n = (dimensionSign n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gradeSign, List.range_succ, List.map_append, negativeSigns_append,
      List.map_singleton, negativeSigns_single, ← gradeSign, ih]
    rw [dimensionSign, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← minusParity_eq]
    rw [mul_comm]
    congr 1
    unfold minusParity
    have parity : (n+1)%2 = 0 ∨ (n+1)%2 = 1 := by omega
    rcases parity with h | h <;> simp [h]

private def inversion (a b i j : Nat) : Bool := (i < j) && !(a < b)

def listInversionSign (values : List Nat) : Int :=
  let slots := List.range values.length
  negativeSigns (slots.flatMap fun j => slots.map fun i =>
    inversion (values[i]?.getD 0) (values[j]?.getD 0) i j)

private theorem negativeSigns_flatMap {α : Type} (xs : List α) (f : α → List Bool) :
    negativeSigns (xs.flatMap f) = (xs.map (fun x => negativeSigns (f x))).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, negativeSigns_append, ih, List.map_cons, List.prod_cons]

private theorem getOfFn_getD {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    (List.ofFn f)[i.val]?.getD 0 = f i := by
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt),
    Option.getD_some, List.getElem_ofFn]

theorem listInversionSign_eq {n : Nat} (values : Fin n → Nat) :
    listInversionSign (List.ofFn values) = inversionSign values := by
  rw [listInversionSign, negativeSigns_flatMap]
  simp only [negativeSigns_prod, List.length_ofFn, range_as_finRange,
    List.map_map, Function.comp_def, getOfFn_getD, inversionSign, inversion, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Fin.lt_def]

private def omitIndex (omitted i : Nat) : Nat := if i < omitted then i else i+1

private theorem omitIndex_eq {n : Nat} (omitted : Fin (n+1)) (i : Fin n) :
    omitIndex omitted.val i.val = (omitted.succAbove i).val := by
  by_cases below : i.castSucc < omitted
  · rw [omitIndex, ite_eq_left (show i.val < omitted.val from below), Fin.succAbove_of_castSucc_lt _ _ below]
    rfl
  · rw [omitIndex, ite_eq_right (show ¬ i.val < omitted.val from below),
      Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt below)]
    rfl

private def facetColors (n omitted : Nat) (labels : List Nat) : List Nat :=
  (List.range n).map fun i => labels[omitIndex omitted i]?.getD 0

private theorem facetColors_eq {n : Nat} (labels : Labeling n) (omitted : Fin (n+1)) :
    facetColors n omitted.val (List.ofFn fun i => (labels i).val) =
      List.ofFn (fun i => (labels (omitted.succAbove i)).val) := by
  rw [facetColors, range_as_finRange, List.map_map, ← List.ofFn_eq_map]
  congr 1
  funext i
  change (List.ofFn fun j => (labels j).val)[omitIndex omitted.val i.val]?.getD 0 = _
  rw [omitIndex_eq, getOfFn_getD]

private def checkFacet (n : Nat) (colors : List Nat) : Bool :=
  let slots := List.range n
  slots.all fun i => colors[i]?.getD 0 != n &&
    slots.all fun j => i == j || colors[i]?.getD 0 != colors[j]?.getD 0

private theorem checkFacet_eq {n : Nat} (labels : Labeling n) (omitted : Fin (n+1)) :
    checkFacet n (facetColors n omitted.val (List.ofFn fun i => (labels i).val)) =
      labels.facetValid omitted := by
  rw [facetColors_eq]
  simp only [checkFacet, range_as_finRange, List.all_map, Function.comp_def, getOfFn_getD, Labeling.facetValid]
  congr 1

def facetListScore (input : Nat × List Nat × List Nat) : Int :=
  let (omitted,order,labels) := input
  let n := order.length
  let colors := facetColors n omitted labels
  if checkFacet n colors then
    gradeSign n * listInversionSign order * (minusParity omitted * listInversionSign colors)
  else 0

theorem facetListScore_eq {n : Nat} (s : Simplex n) (color : PointColor n) (omitted : Fin (n+1)) :
    facetListScore (omitted.val,List.ofFn (fun i => (s.order i).val),
      List.ofFn fun i => (s.labels color i).val) = s.inversionDirectedScore color omitted := by
  rw [facetListScore, List.length_ofFn, Simplex.inversionDirectedScore, Labeling.inversionFacetScore, checkFacet_eq]
  split
  · rw [gradeSign_eq, listInversionSign_eq, facetColors_eq, listInversionSign_eq, minusParity_eq]
  · simp

def listHighFacet (n : Nat) (labels : List Nat) : Option Nat :=
  let row := labels.take (n+1)
  if (List.range (n+1)).all row.contains then some (row.idxOf n)
  else none

theorem listHighFacet_eq {n : Nat} (labels : Labeling n) :
    listHighFacet n (List.ofFn fun i => (labels i).val) = labels.highFacet.map Fin.val := by
  let row := List.ofFn fun i => (labels i).val
  have amount : row.length = n+1 := List.length_ofFn
  have covers :
      (List.range (n+1)).all row.contains = true ↔ labels.Panchromatic := by
    simp only [List.all_eq_true, List.mem_range, List.contains_iff_mem, row, List.mem_ofFn]
    constructor
    · intro found color
      obtain ⟨i,same⟩ := found color.val color.isLt
      exact ⟨i,Fin.ext same⟩
    · intro full color within
      obtain ⟨i,same⟩ := full ⟨color,within⟩
      exact ⟨i,congrArg Fin.val same⟩
  change (if (List.range (n+1)).all (row.take (n+1)).contains then
    some ((row.take (n+1)).idxOf n) else none) = _
  have takeFull : row.take (n+1) = row :=
    (congrArg (fun k => row.take k) amount.symm).trans List.take_length
  rw [takeFull]
  by_cases full : labels.Panchromatic
  · have yes := covers.mpr full
    rw [ite_eq_left yes]
    obtain ⟨k,chosen⟩ := (Labeling.highFacet_exists labels).mpr full
    have high := ((Labeling.highFacet_eq_some labels k).mp chosen).1
    have distinct : Function.Injective labels := Finite.injective_iff_surjective.mpr full
    have rowUnique : row.Nodup := List.nodup_ofFn.mpr (fun i j same => distinct (Fin.ext same))
    have inside : k.val < row.length := by rw [amount]; exact k.isLt
    have what : row[k.val] = n := by
      change (List.ofFn fun i => (labels i).val)[k.val]'inside = n
      rw [List.getElem_ofFn]
      exact congrArg Fin.val high
    rw [chosen, Option.map_some]
    exact congrArg some (by simpa only [what] using rowUnique.idxOf_getElem k.val inside)
  · rw [ite_eq_right (fun yes => full (covers.mp yes))]
    cases chosen : labels.highFacet with
    | none => rfl
    | some k => exact False.elim (full ((Labeling.highFacet_exists labels).mp ⟨k,chosen⟩))

def listPortScore (input : Nat × Option Nat × List Nat × List Nat) : Int :=
  let (height,port,order,labels) := input
  let n := order.length
  match port with
  | some omitted => if n == 0 then 0 else facetListScore (omitted,order,labels)
  | none =>
    if n < height then
      match listHighFacet n labels with
      | none => 0
      | some omitted => -facetListScore (omitted,order,labels)
    else 0

def Port.listIndex {n : Nat} : Port n → Option Nat
  | .up => none
  | .facet k => some k.val

theorem listPortScore_eq {n : Nat} (height : Nat) (s : Simplex n) (color : PointColor n) (p : Port n) :
    listPortScore (height,p.listIndex,List.ofFn (fun i => (s.order i).val),
      List.ofFn fun i => (s.labels color i).val) = s.portScore height color p := by
  cases p with
  | up =>
    simp only [listPortScore, Port.listIndex, Simplex.portScore, List.length_ofFn, listHighFacet_eq]
    split
    · cases (s.labels color).highFacet <;> simp only [Option.map_none, Option.map_some, facetListScore_eq]
    · rfl
  | facet k =>
    simp only [listPortScore, Port.listIndex, List.length_ofFn, beq_iff_eq,
      Simplex.portScore, facetListScore_eq]


ptime_compile facetListScore
ptime_compile listPortScore

end TFNP.Kuhn
