module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnDomain

/-!
# Boundary tests for crossing a grid-cell facet

The forward and backward moves replace one vertex each. If the
replacement leaves the ordered simplex, the shared vertices lie in
the upper or lower face, respectively.
-/

namespace TFNP.Kuhn

@[expose] public section

theorem Simplex.forward_inChamber_iff {n : Nat} {side : Int} (s : Simplex (n+1))
    (domain : s.InChamber side) :
    s.forward.InChamber side ↔ s.vertex (Fin.succ 0) (Fin.last n) < side := by
  constructor
  · exact fun inside => inside.upper _
  · intro within
    apply (Simplex.inChamber_iff side s.forward).mpr
    intro k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · have first := (Simplex.inChamber_iff side s).mp domain (Fin.succ 0)
      have newVertex (j : Fin (n+1)) : s.forward.vertex (Fin.last (n+1)) j =
          s.vertex (Fin.succ 0) j + 1 := s.forward.vertex_last j
      refine ⟨fun j => ?_, fun j => ?_, fun i j le => ?_⟩
      · rw [newVertex]
        have h := first.lower j
        omega
      · rw [newVertex]
        have h := first.sorted (Fin.le_last j)
        omega
      · rw [newVertex, newVertex]
        exact Int.add_le_add_right (first.sorted le) 1
    · rw [s.forward_vertex j]
      exact (Simplex.inChamber_iff side s).mp domain j.succ

theorem Simplex.forward_upperFacet {n : Nat} {side : Int} (s : Simplex (n+1))
    (domain : s.InChamber side) (outside : ¬ s.forward.InChamber side) :
    ∀ k, k ≠ 0 → s.vertex k (Fin.last n) = side := by
  intro k nonzero
  have upper k := ((Simplex.inChamber_iff side s).mp domain k).upper (Fin.last n)
  have reached := fun h => outside ((s.forward_inChamber_iff domain).mpr h)
  have le : (Fin.succ 0 : Fin (n+2)) ≤ k := by
    change 1 ≤ k.val
    have h : k.val ≠ 0 := fun eq => nonzero (Fin.ext eq)
    omega
  have monotone := s.vertex_mono (Fin.last n) le
  exact le_antisymm (upper k) ((le_of_not_gt reached).trans monotone)

theorem Simplex.backward_inChamber_iff {n : Nat} {side : Int} (s : Simplex (n+1))
    (domain : s.InChamber side) :
    s.backward.InChamber side ↔ 0 < s.vertex (Fin.last n).castSucc 0 := by
  have newVertex (j : Fin (n+1)) : s.backward.vertex 0 j =
      s.vertex (Fin.last n).castSucc j - 1 := by
    have shared := congrFun (s.backward_vertex (Fin.last n)) j
    rw [show (Fin.last n).succ = Fin.last (n+1) from Fin.ext rfl, vertex_last] at shared
    rw [vertex_zero]
    omega
  constructor
  · intro inside
    have nonnegative := ((Simplex.inChamber_iff side s.backward).mp inside 0).lower 0
    rw [newVertex] at nonnegative
    omega
  · intro within
    apply (Simplex.inChamber_iff side s.backward).mpr
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · have last := (Simplex.inChamber_iff side s).mp domain (Fin.last n).castSucc
      refine ⟨fun j => ?_, fun j => ?_, fun i j le => ?_⟩
      · rw [newVertex]
        have h := last.sorted (Fin.zero_le j)
        omega
      · rw [newVertex]
        have h := last.upper j
        omega
      · rw [newVertex, newVertex]
        have h := last.sorted le
        omega
    · rw [s.backward_vertex j]
      exact (Simplex.inChamber_iff side s).mp domain j.castSucc

theorem Simplex.backward_lowerFacet {n : Nat} {side : Int} (s : Simplex (n+1))
    (domain : s.InChamber side) (outside : ¬ s.backward.InChamber side) :
    ∀ k, k ≠ Fin.last (n+1) → s.vertex k 0 = 0 := by
  intro k notLast
  have lower k := ((Simplex.inChamber_iff side s).mp domain k).lower 0
  have reached := fun h => outside ((s.backward_inChamber_iff domain).mpr h)
  have le : k ≤ (Fin.last n).castSucc := by
    change k.val ≤ n
    have h : k.val ≠ n+1 := fun eq => notLast (Fin.ext eq)
    have limit := k.isLt
    omega
  have monotone := s.vertex_mono 0 le
  exact le_antisymm (monotone.trans (le_of_not_gt reached)) (lower k)

end

end TFNP.Kuhn
