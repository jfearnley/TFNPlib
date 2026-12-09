import TFNP.Problems.KuhnSperner
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnColorFamily
import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantWidth

/-! # Boundary and witness theorems for succinct Kuhn labels -/

namespace TFNP.KuhnSperner

open Kuhn PTime.Encoding LinearSystem

theorem supported_exists (weights : List Nat) (side : Nat) (positive : 0 < side) :
    ∃ label < weights.length + 1, supports (weights, side, label) = true := by
  by_cases slack : weights.sum < side
  · exact ⟨0, by omega, by simpa [supports] using slack⟩
  · obtain ⟨w, member, positiveWeight⟩ := List.sum_pos_iff_exists_pos_nat.mp (by omega : 0 < weights.sum)
    obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp member
    let label := weights.length - i
    have nonzero : label ≠ 0 := by dsimp [label]; omega
    have index : weights.length - label = i := by dsimp [label]; omega
    refine ⟨label, by dsimp [label]; omega, ?_⟩
    simp only [supports, beq_eq_false_iff_ne.mpr nonzero, Bool.false_eq_true, ↓reduceIte, index,
      List.getElem?_eq_getElem inside, Option.getD_some, Bool.and_eq_true_iff, decide_eq_true_eq]
    exact ⟨Nat.sub_le .., positiveWeight⟩

theorem boundaryColor_supported (weights : List Nat) (side proposed : Nat) (positive : 0 < side) :
    supports (weights, side, boundaryColor (weights, side, proposed)) = true := by
  by_cases fits : supports (weights, side, proposed) = true
  · simp only [boundaryColor, fits, ↓reduceIte]
  · obtain ⟨label, small, supported⟩ := supported_exists weights side positive
    have some : ((List.range (weights.length + 1)).find? (fun i => supports (weights, side, i))).isSome :=
      List.find?_isSome.mpr ⟨label, List.mem_range.mpr small, supported⟩
    cases found : (List.range (weights.length + 1)).find? (fun i => supports (weights, side, i)) with
    | none => rw [found] at some; contradiction
    | some label =>
      have supported := List.find?_some found
      simpa [boundaryColor, fits, found] using supported

theorem supported_range {weights : List Nat} {side label : Nat} (h : supports (weights, side, label) = true) :
    label < weights.length + 1 := by
  by_cases zero : label = 0
  · omega
  · simp only [supports, beq_eq_false_iff_ne.mpr zero, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true_iff, decide_eq_true_eq] at h
    omega

def pointWeights {n : Nat} (point : Fin n → Int) : List Nat :=
  List.ofFn fun i => (weight point i).toNat

theorem pointWeights_sum {n : Nat} (side : Int) (point : Fin n → Int)
    (inside : InOrderedSimplex side point) :
    ((pointWeights point).sum : Int) = ∑ i, weight point i := by
  simp only [pointWeights, List.sum_ofFn, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Int.toNat_of_nonneg (weight_nonnegative point inside i)

theorem color_supported (x : Instance) (positive : 0 < x.side) (weights : List Nat) :
    supports (weights, x.side, color (x, weights)) = true :=
  boundaryColor_supported _ _ _ positive

def Instance.pointColor (x : Instance) (positive : 0 < x.side) : PointColor x.axes.length :=
  fun p => ⟨color (x, pointWeights p), by
    simpa only [pointWeights, List.length_ofFn] using supported_range (color_supported x positive (pointWeights p))⟩

theorem Instance.pointColor_isSperner (x : Instance) (positive : 0 < x.side) :
    IsSperner x.side (x.pointColor positive) := by
  constructor
  · intro point inside isZero
    have index : color (x, pointWeights point) = 0 := congrArg Fin.val isZero
    have fits := color_supported x positive (pointWeights point)
    rw [index] at fits
    have small : (pointWeights point).sum < x.side := by simpa [supports] using fits
    rw [← pointWeights_sum _ _ inside]
    exact_mod_cast small
  · intro point inside i named
    have index : color (x, pointWeights point) = x.axes.length - i.val := by
      change (x.pointColor positive point).val = _
      rw [named]
      simp only [Fin.val_succ, Fin.val_rev]
      have bound := i.isLt
      omega
    have positiveIndex : x.axes.length - i.val ≠ 0 := by have := i.isLt; omega
    have atIndex : (pointWeights point).length - (x.axes.length - i.val) = i.val := by
      simp only [pointWeights, List.length_ofFn]
      have := i.isLt
      omega
    have fits := color_supported x positive (pointWeights point)
    rw [index] at fits
    unfold supports at fits
    simp only [beq_eq_false_iff_ne.mpr positiveIndex, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true_iff, decide_eq_true_eq, atIndex] at fits
    have validIndex : i.val < (pointWeights point).length := by simp [pointWeights]
    have weightPositive : 0 < (weight point i).toNat := by
      have h := fits.2
      rw [List.getElem?_eq_getElem validIndex, Option.getD_some] at h
      simpa only [pointWeights, List.getElem_ofFn] using h
    omega

def Instance.colorFamily (x : Instance) (positive : 0 < x.side) : ColorFamily x.axes.length x.side :=
  ColorFamily.fromColor _ _ (by exact_mod_cast positive.le) (x.pointColor positive) (x.pointColor_isSperner positive)

theorem simplexColors_spec (x : Instance) (positive : 0 < x.side)
    (cell : GridCell x.axes.length x.side) (full : cell.dimension = x.axes.length) :
    simplexColors x cell.key = List.ofFn fun i =>
      (cell.simplex.labels ((x.colorFamily positive).color cell.dimension cell.bound) i).val := by
  rcases cell with ⟨dimension, bound, simplex, domain⟩
  change dimension = x.axes.length at full
  subst dimension
  let cell : GridCell x.axes.length x.side := ⟨x.axes.length, bound, simplex, domain⟩
  change simplexColors x cell.key = _
  have top : (x.colorFamily positive).color x.axes.length bound = x.pointColor positive :=
    ColorFamily.fromColor_top ..
  rw [top]
  apply List.ext_getElem
  · simp only [simplexColors, List.length_map, List.length_range, GridCell.key, List.length_ofFn, cell]
  · intro i h1 h2
    simp only [simplexColors, List.getElem_map, List.getElem_range, List.getElem_ofFn, Simplex.labels, Function.comp_apply]
    let k : Fin (cell.dimension + 1) := ⟨i, by simpa only [List.length_ofFn] using h2⟩
    change color (x, keyVertexWeights (cell.key.origin, cell.key.order, k.val)) =
      color (x, pointWeights (cell.simplex.vertex k))
    rw [cell.keyVertexWeights_correct]
    rfl

theorem Instance.side_fits (x : Instance) : x.side < 2^x.slots.length := by
  apply (magnitudeWidth_spec x.side).trans_le
  apply Nat.pow_le_pow_right (by decide)
  simp [Instance.slots]

theorem Instance.axes_fits (x : Instance) : x.axes.length < 2^x.slots.length := by
  apply Nat.lt_two_pow_self.trans_le
  apply Nat.pow_le_pow_right (by decide)
  simp only [Instance.slots, List.length_append, List.length_cons, List.length_nil]
  omega

theorem panchromatic_solution (x : Instance) (valid : x.valid = true) (positive : 0 < x.side)
    (cell : GridCell x.axes.length x.side) (full : cell.dimension = x.axes.length)
    (colors : (cell.simplex.labels ((x.colorFamily positive).color cell.dimension cell.bound)).Panchromatic) :
    IsSolution x (.panchromatic cell.key) := by
  have cornerWidth : cell.key.origin.length = x.axes.length := (List.length_ofFn ..).trans full
  have orderWidth : cell.key.order.length = x.axes.length := (List.length_ofFn ..).trans full
  have cornerFits : ∀ a ∈ cell.key.origin, a ≤ 2^x.slots.length := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have small := cell.domain.upper i
    have h : (cell.simplex.origin i).toNat < x.side := by omega
    exact (h.trans x.side_fits).le
  have orderFits : ∀ a ∈ cell.key.order, a ≤ 2^x.slots.length := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (((cell.simplex.order i).isLt.trans_eq full).trans x.axes_fits).le
  have chamber := (GridKey.check_spec cell.key x.axes.length x.side).mpr (by rw [cell.decode_key]; rfl)
  have allColors : (List.range (x.axes.length + 1)).all (simplexColors x cell.key).contains = true := by
    apply List.all_eq_true.mpr
    intro label present
    have h : label < cell.dimension + 1 := by rw [full]; exact List.mem_range.mp present
    obtain ⟨i, found⟩ := colors (⟨label, h⟩ : Fin (cell.dimension+1))
    apply List.contains_iff_mem.mpr
    rw [simplexColors_spec x positive cell full]
    exact List.mem_ofFn.mpr ⟨i, congrArg Fin.val found⟩
  simp only [IsSolution, check, simplexCheck, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨valid, panchromatic_length_le x cell.key cornerWidth orderWidth cornerFits orderFits⟩,
    ⟨⟨cornerWidth, chamber⟩, allColors⟩⟩

end TFNP.KuhnSperner
