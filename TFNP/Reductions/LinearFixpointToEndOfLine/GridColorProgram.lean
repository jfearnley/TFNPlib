import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnSampling

/-!
# Displacement coloring using rational fields and lists

Search the coordinates in order for positive displacement against the
contracted clamped trace. The calculation compares unnormalized
rationals, so it needs no additional normalization to choose a color.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt

def displacementSurplus (c : Circuit) (mesh : Nat) (weights : List Nat) (wireValues : List Rational) (i : Nat) :
    Bool :=
  let point : Rational := ⟨Int.ofNat (weights[i]?.getD 0),mesh⟩
  let scale : Rational := ⟨Int.ofNat (mesh-1),mesh⟩
  !(point.le (scale.mulRaw (onOutput c wireValues i)))

def displacementLabel (input : Circuit × Nat × List Nat × List Rational) : Nat :=
  let (c,mesh,weights,wireValues) := input
  match (List.range weights.length).find? (displacementSurplus c mesh weights wireValues) with
  | none => 0
  | some i => weights.length-i

private theorem scaleValue_eq (mesh : Nat) (positive : 0 < mesh) :
    (⟨Int.ofNat (mesh-1),mesh⟩ : Rational).toRat = 1 - 1 / (mesh : Rat) := by
  have den : (mesh : Rat) ≠ 0 := by exact_mod_cast positive.ne'
  have meshSub : (↑(mesh-1) : Rat) = (mesh : Rat)-1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ mesh from positive)
  rw [Rational.toRat_eq_div]
  change (↑(mesh-1) : Rat) / (mesh : Rat) = _
  rw [meshSub, sub_div, div_self den]

private theorem range_as_finRange (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro k left right
    simp only [List.getElem_range, List.getElem_map, List.getElem_finRange]
    rfl

theorem displacementLabel_eq_gridColor {n : Nat} {side : Int} (c : Circuit)
    (mesh : Nat) (positive : 0 < mesh) (point : Fin n → Int)
    (inside : Kuhn.InOrderedSimplex side point) (wireValues : List Rational)
    (outputsPos : ∀ i : Fin n, 0 < (onOutput c wireValues i.val).denominator)
    (outputsEq : ∀ i : Fin n, (onOutput c wireValues i.val).toRat = gridImage c mesh point i) :
    displacementLabel (c,mesh,List.ofFn (fun i => (Kuhn.weight point i).toNat),wireValues) =
      (gridColor c mesh point).val := by
  let weights := List.ofFn fun i => (Kuhn.weight point i).toNat
  have predicate (i : Fin n) :
      displacementSurplus c mesh weights wireValues i.val =
        decide ((1 - 1 / (mesh : Rat)) * gridImage c mesh point i < gridRawPoint mesh point i) := by
    let w : Rational := ⟨Int.ofNat (weights[i.val]?.getD 0),mesh⟩
    let scale : Rational := ⟨Int.ofNat (mesh-1),mesh⟩
    let signal := onOutput c wireValues i.val
    let product := scale.mulRaw signal
    have wPos : 0 < w.denominator := positive
    have signalPos : 0 < signal.denominator := outputsPos i
    have productPos : 0 < product.denominator := Rational.mulRaw_pos positive signalPos
    have weightIndex : i.val < weights.length := by simpa only [weights,List.length_ofFn] using i.isLt
    have pointEq : w.toRat = gridRawPoint mesh point i := by
      rw [show w.toRat = ((weights[i.val]?.getD 0 : Nat) : Rat)/(mesh : Rat) from Rational.toRat_eq_div _,
        List.getElem?_eq_getElem weightIndex, Option.getD_some]
      change (((List.ofFn fun j => (Kuhn.weight point j).toNat)[i.val] : Nat) : Rat) / (mesh : Rat) = _
      rw [List.getElem_ofFn]
      apply congrArg (fun x : Rat => x/(mesh : Rat))
      have h : ((Kuhn.weight point i).toNat : Int) = Kuhn.weight point i :=
        Int.toNat_of_nonneg (Kuhn.weight_nonnegative point inside i)
      change (((Kuhn.weight point i).toNat : Nat) : Rat) = (Kuhn.weight point i : Rat)
      exact_mod_cast h
    have productEq : product.toRat = (1 - 1 / (mesh : Rat)) * gridImage c mesh point i := by
      rw [show product.toRat = scale.toRat * signal.toRat from Rational.mulRaw_toRat _ _,
        scaleValue_eq mesh positive, show signal.toRat = _ from outputsEq i]
    change (!w.le product) = _
    rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_true_eq]
    rw [← productEq, ← pointEq, lt_iff_not_ge]
    rw [← Rational.le_iff_of_pos wPos productPos]
    cases w.le product <;> decide
  unfold displacementLabel gridColor Kuhn.displacementColor Kuhn.displacementIndex
  change (match (List.range weights.length).find? (displacementSurplus c mesh weights wireValues) with
    | none => 0
    | some i => weights.length-i) = _
  rw [show weights.length = n from List.length_ofFn, range_as_finRange, List.find?_map]
  have predicateEq : displacementSurplus c mesh weights wireValues ∘ Fin.val =
      fun i : Fin n => decide ((1-1/(mesh : Rat))*gridImage c mesh point i < gridRawPoint mesh point i) :=
    funext predicate
  rw [predicateEq]
  let chosen := (List.finRange n).find? (fun i => decide
    ((1-1/(mesh : Rat))*gridImage c mesh point i < gridRawPoint mesh point i))
  change (match chosen.map Fin.val with
    | none => 0
    | some i => n-i) = (show Fin (n+1) from
    match chosen with
    | none => 0
    | some i => i.rev.succ).val
  cases chosen with
  | none => rfl
  | some i =>
    change n-i.val = i.rev.succ.val
    simp only [Fin.val_succ, Fin.val_rev]
    have h := i.isLt
    omega

ptime_compile displacementLabel

end TFNP.LinearFixpoint
