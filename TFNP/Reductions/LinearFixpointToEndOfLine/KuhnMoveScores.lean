module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnSperner
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnFacetScores

/-!
# Incidence signs across a shared grid facet

Neighboring cells give the common facet opposite signs. The color
matrix uses the same ordered list of grid vertices on the two sides.
-/

namespace TFNP.Kuhn

@[expose] public section

def Simplex.pathScore {n : Nat} (s : Simplex n) (color : PointColor n) (omitted : Fin (n+1)) : Int :=
  (s.orientation : Int) * (s.labels color).facetScore omitted

theorem Simplex.pathScore_eq_incidence {n : Nat} (s : Simplex n) (color : PointColor n) (k : Fin (n+1)) :
    s.pathScore color k = (s.facetIncidence k : Int) * ((s.labels color).facetMinor k).det := by
  simp only [pathScore, Labeling.facetScore, facetIncidence, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one, mul_assoc]

theorem Simplex.pathScore_ne_zero_iff {n : Nat} (s : Simplex n) (color : PointColor n) (k : Fin (n+1)) :
    s.pathScore color k ≠ 0 ↔ (s.labels color).UsesFacet k := by
  constructor
  · intro nz
    by_contra unused
    exact nz (by simp only [pathScore, Labeling.facetScore_eq_zero _ _ unused, mul_zero])
  · intro used
    exact mul_ne_zero s.orientation.ne_zero ((s.labels color).facetScore_nonzero k used)

theorem Simplex.pathScore_other {n : Nat} (s : Simplex n) (color : PointColor n) (k : Fin (n+1))
    (nz : s.pathScore color k ≠ 0) (low : s.labels color k ≠ Fin.last n) :
    ∃ l, l ≠ k ∧ (∀ j, s.pathScore color j ≠ 0 ↔ j = k ∨ j = l) ∧
      s.pathScore color l = -s.pathScore color k := by
  obtain ⟨l, different, others, sign⟩ := (s.labels color).uses_other_facet_opposite k
    ((s.pathScore_ne_zero_iff color k).mp nz) low
  refine ⟨l, different, fun j => (s.pathScore_ne_zero_iff color j).trans (others j), ?_⟩
  rw [pathScore, sign, mul_neg, pathScore]

theorem Simplex.sharedFacet_pathScore {n : Nat} (s t : Simplex n) (color : PointColor n)
    (k l : Fin (n+1)) (shared : ∀ j, t.vertex (l.succAbove j) = s.vertex (k.succAbove j))
    (opposite : t.facetIncidence l = -s.facetIncidence k) :
    t.pathScore color l = -s.pathScore color k := by
  have sameMinor : (t.labels color).facetMinor l = (s.labels color).facetMinor k := by
    ext i j
    simp only [Labeling.facetMinor, Matrix.of_apply, labels, Function.comp_apply, shared j]
    rfl
  rw [pathScore_eq_incidence, pathScore_eq_incidence, opposite, Units.val_neg, sameMinor, neg_mul]

theorem Simplex.forward_pathScore {n : Nat} (s : Simplex (n+1)) (color : PointColor (n+1)) :
    s.forward.pathScore color (Fin.last (n+1)) = -s.pathScore color 0 :=
  s.sharedFacet_pathScore s.forward color 0 (Fin.last (n+1))
    (by simpa only [Fin.succAbove_zero, Fin.succAbove_last] using s.forward_vertex)
    s.forward_facetIncidence

theorem Simplex.backward_pathScore {n : Nat} (s : Simplex (n+1)) (color : PointColor (n+1)) :
    s.backward.pathScore color 0 = -s.pathScore color (Fin.last (n+1)) :=
  s.sharedFacet_pathScore s.backward color (Fin.last (n+1)) 0
    (by simpa only [Fin.succAbove_zero, Fin.succAbove_last] using s.backward_vertex)
    s.backward_facetIncidence

theorem Simplex.exchange_pathScore {n : Nat} (s : Simplex n) (color : PointColor n)
    (i j : Fin n) (next : j.val = i.val+1) :
    (s.exchange i j).pathScore color j.castSucc = -s.pathScore color j.castSucc := by
  apply s.sharedFacet_pathScore
  · intro k
    apply s.exchange_vertex i j _ next
    intro equal
    exact Fin.succAbove_ne _ _ (Fin.ext equal)
  · apply s.exchange_facetIncidence i j
    intro eq
    have h := congrArg Fin.val eq
    omega

end

end TFNP.Kuhn
