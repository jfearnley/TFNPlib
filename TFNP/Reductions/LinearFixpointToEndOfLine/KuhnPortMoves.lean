module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnColorFamily
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnCrossing
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnPorts

/-!
# Local tests for connecting the oriented grid paths

The chamber test examines the origin and order of the steps. If the
ordinary crossing of a used facet leaves the chamber, the boundary
cell is recovered by dropping the first coordinate.
-/

namespace TFNP.Kuhn

@[expose] public section

def Simplex.chamberCheck {n : Nat} (side : Int) (s : Simplex n) : Bool :=
  (List.finRange n).all fun i =>
    decide (0 ≤ s.origin i) && decide (s.origin i < side) &&
      (List.finRange n).all fun j =>
        decide (i ≤ j → s.origin i ≤ s.origin j) &&
          decide (i < j → s.origin i = s.origin j → s.order.symm j < s.order.symm i)

theorem Simplex.chamberCheck_eq_true {n : Nat} (side : Int) (s : Simplex n) :
    s.chamberCheck side = true ↔ s.InChamber side := by
  simp only [chamberCheck, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun checked => ⟨fun i => (checked i).1.1, fun i => (checked i).1.2,
    fun _ _ le => ((checked _).2 _).1 le, fun lt equal => ((checked _).2 _).2 lt equal⟩,
    fun domain i => ⟨⟨domain.lower i, domain.upper i⟩,
      fun j => ⟨fun le => domain.sorted le, domain.tiedOrder⟩⟩⟩

theorem Simplex.lift_usesFacet_iff {n : Nat} (s : Simplex n) (small : PointColor n) (large : PointColor (n+1))
    (compatible : ∀ j : Fin (n+1), s.lift.labels large j.castSucc = (s.labels small j).castSucc) :
    (s.lift.labels large).UsesFacet (Fin.last (n+1)) ↔ (s.labels small).Panchromatic := by
  constructor
  · intro facet c
    obtain ⟨j, ⟨notLast, colored⟩, _⟩ := facet.2 c
    let k := j.castPred notLast
    have castEq : k.castSucc = j := Fin.castSucc_castPred j notLast
    refine ⟨k, Fin.castSucc_inj.mp ?_⟩
    rw [← compatible k, castEq, colored]
  · intro full
    obtain ⟨k, h⟩ := (Labeling.highFacet_exists _).mpr full
    obtain ⟨high, used⟩ := (Labeling.highFacet_eq_some _ _).mp h
    apply (s.lift.directedScore_ne_zero_iff _ _).mp
    rw [s.lift_directedScore small large compatible k used high]
    exact (s.directedScore_ne_zero_iff _ _).mpr used

theorem Simplex.lift_cross_last_outside {n : Nat} {side : Int} (s : Simplex n)
    (domain : s.InChamber side) (sidePositive : 0 < side) :
    ¬ (s.lift.cross (Fin.last (n+1))).1.InChamber side := by
  rw [cross_last]
  intro within
  have positive := (s.lift.backward_inChamber_iff (s.lift_inChamber sidePositive domain)).mp within
  rw [s.lift_vertex_zero] at positive
  exact (lt_irrefl 0) positive

theorem Simplex.cross_outside_order {n : Nat} {side : Int} (s : Simplex (n+1))
    (domain : s.InChamber side) {color : PointColor (n+1)} (proper : IsSperner side color)
    (k : Fin (n+2)) (used : (s.labels color).UsesFacet k) (outside : ¬ (s.cross k).1.InChamber side) :
    s.order (Fin.last n) = 0 := by
  obtain ⟨low, _, lifts, _⟩ := s.cross_outside_is_lift domain proper k used outside
  rw [← lifts, lift_order_last]

theorem Simplex.cross_outside_restrictLower {n : Nat} {side : Int} (s : Simplex (n+1))
    (domain : s.InChamber side) {color : PointColor (n+1)} (proper : IsSperner side color)
    (k : Fin (n+2)) (used : (s.labels color).UsesFacet k) (outside : ¬ (s.cross k).1.InChamber side)
    (lastOrder : s.order (Fin.last n) = 0) :
    let low := s.restrictLower lastOrder
    low.InChamber side ∧ low.lift = s ∧ k = Fin.last (n+1) := by
  obtain ⟨low, domainLow, lifts, last⟩ := s.cross_outside_is_lift domain proper k used outside
  have zero : s.origin 0 = 0 := by rw [← lifts, lift_origin_zero]
  have liftRestricted := s.lift_restrictLower zero lastOrder
  have same : s.restrictLower lastOrder = low := Simplex.lift_injective (liftRestricted.trans lifts.symm)
  exact ⟨same ▸ domainLow, liftRestricted, last⟩

end

end TFNP.Kuhn
