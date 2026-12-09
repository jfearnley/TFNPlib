module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnBoundary
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnChamberMoves
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnExchangeBoundary
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnLiftScores

/-!
# Resolving a path facet into its neighboring cell

The usual facet crossing is an involution on cells together with
their omitted vertices. On a path facet, its only possible exit from
the ordered simplex is at the lower face.
-/

namespace TFNP.Kuhn

@[expose] public section

def Simplex.cross {n : Nat} (s : Simplex (n+1)) (k : Fin (n+2)) :
    Simplex (n+1) × Fin (n+2) :=
  if first : k = 0 then (s.forward, Fin.last (n+1))
  else if last : k = Fin.last (n+1) then (s.backward, 0)
  else (s.exchange (k.pred first) (k.castPred last), k)

theorem Simplex.cross_zero {n : Nat} (s : Simplex (n+1)) :
    s.cross 0 = (s.forward, Fin.last (n+1)) := by
  rw [cross, dite_eq_left rfl]

theorem Simplex.cross_last {n : Nat} (s : Simplex (n+1)) :
    s.cross (Fin.last (n+1)) = (s.backward, 0) := by
  have nonzero : Fin.last (n+1) ≠ 0 := by
    intro equal
    have values := congrArg Fin.val equal
    change n+1 = 0 at values
    omega
  rw [cross, dite_eq_right nonzero, dite_eq_left rfl]

theorem Simplex.cross_middle {n : Nat} (s : Simplex (n+1)) (k : Fin (n+2))
    (first : k ≠ 0) (last : k ≠ Fin.last (n+1)) :
    s.cross k = (s.exchange (k.pred first) (k.castPred last), k) := by
  rw [cross, dite_eq_right first, dite_eq_right last]

private theorem middle_steps {n : Nat} (k : Fin (n+2)) (first : k ≠ 0) (last : k ≠ Fin.last (n+1)) :
    (k.castPred last).val = (k.pred first).val+1 := by
  have positive : k.val ≠ 0 := fun h => first (Fin.ext h)
  change k.val = k.val-1+1
  omega

theorem Simplex.cross_involution {n : Nat} (s : Simplex (n+1)) (k : Fin (n+2)) :
    (s.cross k).1.cross (s.cross k).2 = (s,k) := by
  by_cases first : k = 0
  · subst k
    rw [cross_zero, cross_last, backward_forward]
  by_cases last : k = Fin.last (n+1)
  · subst k
    rw [cross_last, cross_zero, forward_backward]
  rw [cross_middle _ _ first last]
  change (s.exchange (k.pred first) (k.castPred last)).cross k = _
  rw [cross_middle _ _ first last, exchange_twice]

theorem Simplex.cross_pathScore {n : Nat} (s : Simplex (n+1)) (color : PointColor (n+1)) (k : Fin (n+2)) :
    (s.cross k).1.pathScore color (s.cross k).2 = -s.pathScore color k := by
  by_cases first : k = 0
  · subst k
    rw [cross_zero]
    exact s.forward_pathScore color
  by_cases last : k = Fin.last (n+1)
  · subst k
    rw [cross_last]
    exact s.backward_pathScore color
  rw [cross_middle _ _ first last]
  simpa only [Fin.castSucc_castPred] using
    s.exchange_pathScore color (k.pred first) (k.castPred last) (middle_steps k first last)

theorem Simplex.cross_directedScore {n : Nat} (s : Simplex (n+1)) (color : PointColor (n+1)) (k : Fin (n+2)) :
    (s.cross k).1.directedScore color (s.cross k).2 = -s.directedScore color k := by
  rw [directedScore, s.cross_pathScore, mul_neg, directedScore]

/-- Every path facet has either a same-dimensional neighbor or the
lower-dimensional simplex whose lift meets the facet. -/
theorem Simplex.cross_outside_is_lift {n : Nat} {side : Int} (s : Simplex (n+1))
    (domain : s.InChamber side) {color : PointColor (n+1)} (proper : IsSperner side color)
    (k : Fin (n+2)) (used : (s.labels color).UsesFacet k) (outside : ¬ (s.cross k).1.InChamber side) :
    ∃ low : Simplex n, low.InChamber side ∧ low.lift = s ∧ k = Fin.last (n+1) := by
  by_cases first : k = 0
  · subst k
    rw [cross_zero] at outside
    exact False.elim (s.not_uses_upperFacet domain proper 0 (s.forward_upperFacet domain outside) used)
  by_cases last : k = Fin.last (n+1)
  · subst k
    rw [cross_last] at outside
    exact s.lowerFacet_is_lift domain _ (s.backward_lowerFacet domain outside)
  rw [cross_middle _ _ first last] at outside
  obtain ⟨axis, later, zero⟩ := s.exchange_diagonalFacet domain (k.pred first) (k.castPred last)
    (middle_steps k first last) outside
  rw [Fin.castSucc_castPred] at zero
  exact False.elim (s.not_uses_zeroWeightFacet domain proper k axis later zero used)

end

end TFNP.Kuhn
