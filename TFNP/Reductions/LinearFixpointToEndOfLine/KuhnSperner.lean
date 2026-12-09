module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnLabels
public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnWeights

/-!
# Boundary-respecting colors on integer coordinates

A coordinate color requires positive weight. The slack color requires
total weight strictly below the grid side length. These rules exclude
path facets on every outer face except the first coordinate's zero face.
-/

namespace TFNP.Kuhn

open scoped BigOperators

@[expose] public section

abbrev PointColor (n : Nat) := (Fin n → Int) → Fin (n+1)

structure IsSperner {n : Nat} (side : Int) (color : PointColor n) : Prop where
  slack : ∀ point, InOrderedSimplex side point → color point = 0 → ∑ i, weight point i < side
  coordinate : ∀ point, InOrderedSimplex side point → ∀ i, color point = i.rev.succ → 0 < weight point i

def Simplex.labels {n : Nat} (s : Simplex n) (color : PointColor n) : Labeling n :=
  color ∘ s.vertex

theorem weight_zero {n : Nat} (point : Fin (n+1) → Int) : weight point 0 = point 0 := by
  change prefixCoordinate point (0+1) - prefixCoordinate point 0 = _
  rw [prefixCoordinate_succ _ (Nat.zero_lt_succ n), prefixCoordinate_zero, sub_zero]
  rfl

theorem weight_sum_last {n : Nat} (point : Fin (n+1) → Int) :
    (∑ i, weight point i) = point (Fin.last n) := by
  rw [weight_sum, prefixCoordinate_succ _ (Nat.lt_succ_self n)]
  rfl

theorem Simplex.not_uses_upperFacet {n : Nat} {side : Int} (s : Simplex (n+1))
    (domain : s.InChamber side) {color : PointColor (n+1)} (proper : IsSperner side color)
    (omitted : Fin (n+2)) (upper : ∀ k, k ≠ omitted → s.vertex k (Fin.last n) = side) :
    ¬ (s.labels color).UsesFacet omitted := by
  intro used
  obtain ⟨k, ⟨different, zero⟩, _⟩ := used.2 0
  have point := (s.inChamber_iff side).mp domain k
  have slack := proper.slack _ point (show color (s.vertex k) = 0 from zero)
  rw [weight_sum_last, upper k different] at slack
  exact (lt_irrefl side) slack

theorem Simplex.not_uses_zeroWeightFacet {n : Nat} {side : Int} (s : Simplex n)
    (domain : s.InChamber side) {color : PointColor n} (proper : IsSperner side color)
    (omitted : Fin (n+1)) (axis : Fin n) (nonfirst : 0 < axis.val)
    (zeroWeight : ∀ k, k ≠ omitted → weight (s.vertex k) axis = 0) :
    ¬ (s.labels color).UsesFacet omitted := by
  intro used
  have before : axis.rev.succ.val < n := by
    simp only [Fin.val_succ, Fin.val_rev]
    have bound := axis.isLt
    omega
  obtain ⟨k, ⟨different, colored⟩, _⟩ := used.2 ⟨axis.rev.succ.val,before⟩
  have point := (s.inChamber_iff side).mp domain k
  have positive := proper.coordinate _ point axis (show color (s.vertex k) = axis.rev.succ from colored)
  rw [zeroWeight k different] at positive
  exact (lt_irrefl 0) positive

end

end TFNP.Kuhn
