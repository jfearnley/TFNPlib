module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnBoundary
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnMoveScores
public import Mathlib.GroupTheory.Perm.Option

/-!
# Path signs across the lower face

A fully colored lower-dimensional cell is connected to its lift. A
dimension-dependent orientation gives the lifted face the same sign
as the lower cell's unique path facet. The new edge occupies the
opposite sign at the lower cell.
-/

namespace TFNP.Kuhn

@[expose] public section

theorem extendOrder_sign {n : Nat} (e : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (extendOrder e) = Equiv.Perm.sign e := by
  have conjugate : extendOrder e = (finSuccEquiv n).symm.permCongr (Equiv.optionCongr e) := by
    ext j
    rfl
  rw [conjugate, Equiv.Perm.sign_permCongr, Equiv.optionCongr_sign]

theorem Simplex.lift_facetIncidence {n : Nat} (s : Simplex n) :
    s.lift.facetIncidence (Fin.last (n+1)) = -s.orientation := by
  simp only [facetIncidence, orientation, lift, Equiv.Perm.sign_trans, sign_finRotate,
    Nat.add_sub_cancel, extendOrder_sign, Fin.val_last, pow_succ (-1 : Intˣ) n]
  calc
    _ = Equiv.Perm.sign s.order * ((-1 : Intˣ)^n * (-1)^n) * (-1) := by ac_rfl
    _ = _ := by rw [← mul_pow]; simp

private theorem liftMinor_det {n : Nat} (small : Labeling n) (large : Labeling (n+1))
    (compatible : ∀ j : Fin (n+1), large j.castSucc = (small j).castSucc)
    (k : Fin (n+1)) (used : small.UsesFacet k) (high : small k = Fin.last n) :
    (large.facetMinor (Fin.last (n+1))).det = (-1 : Int)^n * small.facetScore k := by
  let A := large.facetMinor (Fin.last (n+1))
  have entry (i j : Fin (n+1)) : A i j = if small j = i then 1 else 0 := by
    simp only [A, Labeling.facetMinor, Matrix.of_apply, Fin.succAbove_last, compatible,
      Fin.castSucc_inj]
  have minor : A.submatrix (Fin.last n).succAbove k.succAbove = small.facetMinor k := by
    ext i j
    rw [Matrix.submatrix_apply, entry, Fin.succAbove_last]
    rfl
  change A.det = _
  rw [Matrix.det_succ_row A (Fin.last n), Finset.sum_eq_single k]
  · rw [entry, ite_eq_left high, minor, Fin.val_last, pow_add, mul_one, Labeling.facetScore, mul_assoc]
  · intro j _ different
    rw [entry, ite_eq_right (used.1 j different), mul_zero, zero_mul]
  · simp

theorem Simplex.lift_pathScore {n : Nat} (s : Simplex n) (small : PointColor n) (large : PointColor (n+1))
    (compatible : ∀ j : Fin (n+1), s.lift.labels large j.castSucc = (s.labels small j).castSucc)
    (k : Fin (n+1)) (used : (s.labels small).UsesFacet k) (high : s.labels small k = Fin.last n) :
    s.lift.pathScore large (Fin.last (n+1)) = (-1 : Int)^(n+1) * s.pathScore small k := by
  rw [pathScore_eq_incidence, lift_facetIncidence, Units.val_neg, liftMinor_det _ _ compatible k used high,
    pathScore, pow_succ]
  ring

/-- Reorient successive dimensions so a lifted face and the lower
simplex's sole path facet have equal scores. -/
def dimensionSign : Nat → Intˣ
  | 0 => 1
  | n+1 => (-1)^(n+1) * dimensionSign n

def Simplex.directedScore {n : Nat} (s : Simplex n) (color : PointColor n) (k : Fin (n+1)) : Int :=
  (dimensionSign n : Int) * s.pathScore color k

theorem Simplex.lift_directedScore {n : Nat} (s : Simplex n) (small : PointColor n) (large : PointColor (n+1))
    (compatible : ∀ j : Fin (n+1), s.lift.labels large j.castSucc = (s.labels small j).castSucc)
    (k : Fin (n+1)) (used : (s.labels small).UsesFacet k) (high : s.labels small k = Fin.last n) :
    s.lift.directedScore large (Fin.last (n+1)) = s.directedScore small k := by
  rw [directedScore, dimensionSign, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    s.lift_pathScore small large compatible k used high, directedScore]
  calc
    _ = ((-1 : Int)^(n+1) * (-1)^(n+1)) * ((dimensionSign n : Int) * s.pathScore small k) := by
      ac_rfl
    _ = _ := by rw [← mul_pow]; simp

end

end TFNP.Kuhn
