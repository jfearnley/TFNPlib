module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnPorts

/-!
# Degrees of the oriented grid paths

Each nonzero port has an opposite port unless the cell is the
zero-dimensional start or is fully colored at the top dimension.
No cell has two ports in the same direction.
-/

namespace TFNP.Kuhn

@[expose] public section

theorem Simplex.portScore_base {height : Nat} (positive : 0 < height) (s : Simplex 0)
    (color : PointColor 0) : s.portScore height color .up = -1 := by
  have full : (s.labels color).Panchromatic := by
    intro i
    refine ⟨0, Fin.ext ?_⟩
    have left := ((s.labels color) 0).isLt
    have right := i.isLt
    omega
  obtain ⟨k, high⟩ := (Labeling.highFacet_exists _).mpr full
  have order : s.order = Equiv.refl _ := by
    ext j
    exact Fin.elim0 j
  rw [s.portScore_up_of_highFacet _ _ positive k high]
  simp only [directedScore, dimensionSign, Units.val_one, one_mul, pathScore_eq_incidence, facetIncidence,
    orientation, order, Equiv.Perm.sign_refl, Units.val_pow_eq_pow_val, Units.val_neg,
    one_mul, Matrix.det_fin_zero]
  have zero : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  rw [zero, pow_zero, mul_one]

theorem Simplex.portScore_pair_or_endpoint {n height : Nat} (bound : n ≤ height) (s : Simplex n)
    (color : PointColor n) (p : Port n) (active : s.portScore height color p ≠ 0) :
    (∃ q, s.portScore height color q = -s.portScore height color p ∧
      ∀ r, s.portScore height color r ≠ 0 → r = p ∨ r = q) ∨
    ((n = 0 ∨ n = height ∧ (s.labels color).Panchromatic) ∧
      ∀ r, s.portScore height color r ≠ 0 → r = p) := by
  let labels := s.labels color
  have facetActive (positive : n ≠ 0) (j : Fin (n+1)) :
      s.portScore height color (.facet j) ≠ 0 ↔ labels.UsesFacet j := by
    rw [s.portScore_facet_of_pos height color positive j, s.directedScore_ne_zero_iff]
  have upActive : s.portScore height color .up ≠ 0 ↔ n < height ∧ labels.Panchromatic :=
    s.portScore_up_ne_zero_iff height color
  cases p with
  | up =>
    obtain ⟨below, full⟩ := upActive.mp active
    by_cases zero : n = 0
    · refine .inr ⟨.inl zero, fun r h => ?_⟩
      cases r with
      | up => rfl
      | facet j => exact False.elim (h (by simp only [portScore, zero, ↓reduceIte]))
    · obtain ⟨k, high⟩ := (Labeling.highFacet_exists labels).mpr full
      have label := (labels.highFacet_eq_some k).mp high
      refine .inl ⟨.facet k, ?_, fun r h => ?_⟩
      · rw [s.portScore_up_of_highFacet height color below k high,
          s.portScore_facet_of_pos height color zero, neg_neg]
      · cases r with
        | up => exact .inl rfl
        | facet j =>
          have same := labels.unique_facet_of_uses_last k label.1 j ((facetActive zero j).mp h)
          exact .inr (congrArg Port.facet same)
  | facet k =>
    have positive : n ≠ 0 := fun zero => active (by simp only [portScore, zero, ↓reduceIte])
    have used := (facetActive positive k).mp active
    by_cases high : labels k = Fin.last n
    · have full := labels.panchromatic_of_uses_last k used high
      by_cases below : n < height
      · refine .inl ⟨.up, ?_, fun r h => ?_⟩
        · rw [s.portScore_up_of_highFacet height color below k ((labels.highFacet_eq_some k).mpr ⟨high,used⟩),
            s.portScore_facet_of_pos height color positive]
        · cases r with
          | up => exact .inr rfl
          | facet j =>
            have same := labels.unique_facet_of_uses_last k high j ((facetActive positive j).mp h)
            exact .inl (congrArg Port.facet same)
      · refine .inr ⟨.inr ⟨by omega, full⟩, fun r h => ?_⟩
        cases r with
        | up => exact False.elim (below (upActive.mp h).1)
        | facet j =>
          have same := labels.unique_facet_of_uses_last k high j ((facetActive positive j).mp h)
          exact congrArg Port.facet same
    · obtain ⟨l, _, visits, opposite⟩ := s.directedScore_other color k used high
      have notFull := (labels.uses_other_facet k used high).choose_spec.2.2.2
      refine .inl ⟨.facet l, ?_, fun r h => ?_⟩
      · rwa [s.portScore_facet_of_pos height color positive, s.portScore_facet_of_pos height color positive]
      · cases r with
        | up => exact False.elim (notFull (upActive.mp h).2)
        | facet j =>
          rcases (visits j).mp ((facetActive positive j).mp h) with rfl | rfl
          · exact .inl rfl
          · exact .inr rfl

theorem Simplex.portScore_unique_direction {n height : Nat} (bound : n ≤ height) (s : Simplex n)
    (color : PointColor n) (p q : Port n) :
    (s.portScore height color p < 0 ∧ s.portScore height color q < 0 ∨
      0 < s.portScore height color p ∧ 0 < s.portScore height color q) → p = q := by
  intro same
  have activeP : s.portScore height color p ≠ 0 := by rcases same with h | h <;> omega
  have activeQ : s.portScore height color q ≠ 0 := by rcases same with h | h <;> omega
  rcases s.portScore_pair_or_endpoint bound color p activeP with ⟨r, opposite, onlyTwo⟩ | ⟨_, onlyOne⟩
  · rcases onlyTwo q activeQ with rfl | rfl
    · rfl
    · rcases same with h | h <;> omega
  · exact (onlyOne q activeQ).symm

end

end TFNP.Kuhn
