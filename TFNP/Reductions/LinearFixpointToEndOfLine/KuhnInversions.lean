module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnLiftScores

/-!
# Computing path signs by pair comparisons

At a path facet, the color minor is a permutation matrix. The code
first checks the column colors and then uses inversion parity. This
avoids computing a general determinant to choose an adjacent cell.
-/

namespace TFNP.Kuhn

open scoped BigOperators

@[expose] public section

def inversionSign {n : Nat} (values : Fin n → Nat) : Int :=
  ((List.finRange n).map fun j =>
    ((List.finRange n).map fun i => if i < j ∧ ¬ values i < values j then (-1 : Int) else 1).prod).prod

theorem inversionSign_eq_perm_sign {n : Nat} (perm : Equiv.Perm (Fin n)) :
    inversionSign (fun j => (perm j).val) = (perm.sign : Int) := by
  rw [inversionSign, ← Fin.prod_univ_def, perm.sign_eq_prod_prod_Iio, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Fin.prod_univ_def, Units.coe_prod]
  have below : Finset.Iio j = Finset.univ.filter (fun i => i < j) := by
    ext i
    simp
  rw [below, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases within : i < j
  · by_cases order : perm i < perm j
    · have smaller : (perm i).val < (perm j).val := order
      simp [within, order, smaller]
    · have notSmaller : ¬ (perm i).val < (perm j).val := order
      simp [within, order, notSmaller]
  · simp [within]

def Labeling.facetValid {n : Nat} (labels : Labeling n) (omitted : Fin (n+1)) : Bool :=
  let cols (i : Fin n) := labels (omitted.succAbove i)
  (List.finRange n).all fun i =>
    cols i != Fin.last n && (List.finRange n).all fun j => i == j || cols i != cols j

theorem Labeling.facetValid_eq_true {n : Nat} (labels : Labeling n) (omitted : Fin (n+1)) :
    labels.facetValid omitted = true ↔ labels.UsesFacet omitted := by
  simp only [facetValid, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro checked
    apply labels.usesFacet_of_columns omitted (fun j => (checked j).1)
    intro i j same
    rcases (checked i).2 j with equal | different
    · exact equal
    · exact False.elim (different same)
  · intro used i
    obtain ⟨order, ordered⟩ := labels.facetColorOrder omitted used
    refine ⟨used.1 _ (Fin.succAbove_ne _ _), fun j => ?_⟩
    by_cases equal : i = j
    · exact .inl equal
    · exact .inr (fun same => equal (order.injective (Fin.castSucc_inj.mp ((ordered i).trans (same.trans (ordered j).symm)))))

def Labeling.inversionFacetScore {n : Nat} (labels : Labeling n) (omitted : Fin (n+1)) : Int :=
  if labels.facetValid omitted then
    (-1)^omitted.val * inversionSign (fun j => (labels (omitted.succAbove j)).val)
  else 0

theorem Labeling.inversionFacetScore_eq {n : Nat} (labels : Labeling n) (omitted : Fin (n+1)) :
    labels.inversionFacetScore omitted = labels.facetScore omitted := by
  by_cases used : labels.UsesFacet omitted
  · rw [inversionFacetScore, ite_eq_left ((labels.facetValid_eq_true _).mpr used)]
    obtain ⟨order, ordered⟩ := labels.facetColorOrder omitted used
    have values : (fun j => (labels (omitted.succAbove j)).val) = fun j => (order j).val := by
      funext j
      exact congrArg Fin.val (ordered j).symm
    rw [values, inversionSign_eq_perm_sign, facetScore, labels.facetMinor_eq_sign omitted order ordered]
  · have checked : ¬ labels.facetValid omitted = true :=
      fun ok => used ((labels.facetValid_eq_true _).mp ok)
    rw [inversionFacetScore, ite_eq_right checked, labels.facetScore_eq_zero _ used]

def Simplex.inversionDirectedScore {n : Nat} (s : Simplex n) (color : PointColor n) (k : Fin (n+1)) : Int :=
  (dimensionSign n : Int) * (inversionSign fun j => (s.order j).val) *
    (s.labels color).inversionFacetScore k

theorem Simplex.inversionDirectedScore_eq {n : Nat} (s : Simplex n) (color : PointColor n) (k : Fin (n+1)) :
    s.inversionDirectedScore color k = s.directedScore color k := by
  rw [inversionDirectedScore, inversionSign_eq_perm_sign, Labeling.inversionFacetScore_eq,
    directedScore, pathScore, orientation, mul_assoc]

end

end TFNP.Kuhn
