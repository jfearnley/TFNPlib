module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnSimplex

/-!
# Facets carrying all lower colors

In a labeled (n)-simplex, a facet is used by the path when it contains
each of the first (n) colors exactly once. A simplex with such a facet
has either one path facet and all colors, or two path facets and one
duplicated lower color.
-/

namespace TFNP.Kuhn

@[expose] public section

abbrev Labeling (n : Nat) := Fin (n+1) → Fin (n+1)

def Labeling.UsesFacet {n : Nat} (labels : Labeling n) (omitted : Fin (n+1)) : Prop :=
  (∀ j, j ≠ omitted → labels j ≠ Fin.last n) ∧
    ∀ c : Fin n, ∃! j, j ≠ omitted ∧ labels j = c.castSucc

def Labeling.Panchromatic {n : Nat} (labels : Labeling n) : Prop :=
  Function.Surjective labels

private theorem lowerColor {n : Nat} {value : Fin (n+1)} (notLast : value ≠ Fin.last n) :
    ∃ c : Fin n, value = c.castSucc := by
  have notVal : value.val ≠ n := fun eq => notLast (Fin.ext eq)
  have below : value.val < n := by have hi := value.isLt; omega
  exact ⟨⟨value.val, below⟩, Fin.ext rfl⟩

theorem Labeling.panchromatic_of_uses_last {n : Nat} (labels : Labeling n) (i : Fin (n+1))
    (uses : labels.UsesFacet i) (last : labels i = Fin.last n) : labels.Panchromatic := by
  intro c
  by_cases high : c = Fin.last n
  · exact ⟨i, last.trans high.symm⟩
  · obtain ⟨lc, rfl⟩ := lowerColor high
    obtain ⟨j, ⟨_, label⟩, _⟩ := uses.2 lc
    exact ⟨j, label⟩

theorem Labeling.unique_facet_of_uses_last {n : Nat} (labels : Labeling n) (i : Fin (n+1))
    (last : labels i = Fin.last n) (j : Fin (n+1)) (uses : labels.UsesFacet j) : j = i := by
  by_contra opposite
  exact uses.1 i (fun h => opposite h.symm) last

theorem Labeling.panchromatic_facet {n : Nat} (labels : Labeling n) (full : labels.Panchromatic) :
    ∃! i, labels.UsesFacet i := by
  obtain ⟨i, high⟩ := full (Fin.last n)
  have distinct : Function.Injective labels := Finite.injective_iff_surjective.mpr full
  refine ⟨i, ⟨?_, ?_⟩, fun j hj => labels.unique_facet_of_uses_last i high j hj⟩
  · intro j ne same
    exact ne (distinct (same.trans high.symm))
  · intro color
    obtain ⟨j, label⟩ := full color.castSucc
    refine ⟨j, ⟨?_, label⟩, fun k hk => distinct (hk.2.trans label.symm)⟩
    intro same
    have indices := congrArg Fin.val (label.symm.trans (same ▸ high))
    exact (Nat.ne_of_lt color.isLt) indices

theorem Labeling.uses_other_facet {n : Nat} (labels : Labeling n) (i : Fin (n+1))
    (uses : labels.UsesFacet i) (dup : labels i ≠ Fin.last n) :
    ∃ j, j ≠ i ∧ labels j = labels i ∧
      (∀ k, labels.UsesFacet k ↔ k = i ∨ k = j) ∧ ¬labels.Panchromatic := by
  obtain ⟨c, color⟩ := lowerColor dup
  obtain ⟨j, ⟨different, same⟩, _⟩ := uses.2 c
  have sameLabel : labels j = labels i := same.trans color.symm
  have noHigh (k : Fin (n+1)) : labels k ≠ Fin.last n := by
    by_cases h : k = i
    · simpa only [h] using dup
    · exact uses.1 k h
  have other : labels.UsesFacet j := by
    refine ⟨fun k _ => noHigh k, ?_⟩
    intro a
    by_cases eq : a = c
    · subst a
      refine ⟨i, ⟨different.symm, color⟩, ?_⟩
      intro k ⟨kNeJ, hColor⟩
      by_contra kNeI
      obtain ⟨v, hv, unique⟩ := uses.2 c
      have vk := unique k ⟨kNeI, hColor⟩
      have vj := unique j ⟨different, same⟩
      exact kNeJ (vk.trans vj.symm)
    · obtain ⟨k, ⟨kNeI, hColor⟩, unique⟩ := uses.2 a
      have kNeJ : k ≠ j := by
        intro sameVertex
        apply eq
        exact Fin.castSucc_inj.mp (hColor.symm.trans (sameVertex ▸ same))
      refine ⟨k, ⟨kNeJ, hColor⟩, ?_⟩
      intro p ⟨_, pColor⟩
      have pNeI : p ≠ i := by
        intro sameVertex
        apply eq
        exact Fin.castSucc_inj.mp (pColor.symm.trans (sameVertex ▸ color))
      exact unique p ⟨pNeI, pColor⟩
  refine ⟨j, different, sameLabel, ?_, ?_⟩
  · intro k
    constructor
    · intro selected
      by_contra! neq
      obtain ⟨v, _, unique⟩ := selected.2 c
      exact different ((unique j ⟨fun h => neq.2 h.symm, same⟩).trans (unique i ⟨fun h => neq.1 h.symm, color⟩).symm)
    · rintro (rfl | rfl)
      · exact uses
      · exact other
  · intro full
    obtain ⟨k, hk⟩ := full (Fin.last n)
    exact noHigh k hk

end

end TFNP.Kuhn
