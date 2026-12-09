module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnInversions

/-!
# Incoming and outgoing ports of a grid cell

A cell has ports on its facets and one port leading to its lift.
Positive and negative scores identify the two directions. A lift port
exists exactly at a fully colored cell below the top dimension.
-/

namespace TFNP.Kuhn

@[expose] public section

inductive Port (n : Nat) where
  | facet (omitted : Fin (n+1))
  | up
  deriving DecidableEq, Repr

def Labeling.highFacet {n : Nat} (labels : Labeling n) : Option (Fin (n+1)) :=
  (List.finRange (n+1)).find? (fun k => labels k == Fin.last n && labels.facetValid k)

theorem Labeling.highFacet_eq_some {n : Nat} (labels : Labeling n) (k : Fin (n+1)) :
    labels.highFacet = some k ↔ labels k = Fin.last n ∧ labels.UsesFacet k := by
  have found (j : Fin (n+1)) (eq : labels.highFacet = some j) :
      labels j = Fin.last n ∧ labels.UsesFacet j := by
    have yes := (List.find?_eq_some_iff_append.mp eq).1
    simpa only [Bool.and_eq_true, beq_iff_eq, facetValid_eq_true] using yes
  refine ⟨found k, ?_⟩
  rintro ⟨high, used⟩
  cases result : labels.highFacet with
  | none =>
    have absent := List.find?_eq_none.mp result k (List.mem_finRange k)
    simp only [high, beq_self_eq_true, Bool.true_and, (labels.facetValid_eq_true _).mpr used] at absent
    exact False.elim (absent trivial)
  | some j =>
    have same := labels.unique_facet_of_uses_last k high j (found j result).2
    rw [same]

theorem Labeling.highFacet_exists {n : Nat} (labels : Labeling n) :
    (∃ k, labels.highFacet = some k) ↔ labels.Panchromatic := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨high, used⟩ := (labels.highFacet_eq_some k).mp h
    exact labels.panchromatic_of_uses_last k used high
  · intro full
    obtain ⟨k, high⟩ := full (Fin.last n)
    obtain ⟨j, used, _⟩ := labels.panchromatic_facet full
    have same := labels.unique_facet_of_uses_last k high j used
    exact ⟨k, (labels.highFacet_eq_some k).mpr ⟨high, same ▸ used⟩⟩

theorem Simplex.directedScore_ne_zero_iff {n : Nat} (s : Simplex n) (color : PointColor n) (k : Fin (n+1)) :
    s.directedScore color k ≠ 0 ↔ (s.labels color).UsesFacet k := by
  rw [directedScore, mul_ne_zero_iff, and_iff_right (dimensionSign n).ne_zero, s.pathScore_ne_zero_iff]

theorem Simplex.directedScore_other {n : Nat} (s : Simplex n) (color : PointColor n) (k : Fin (n+1))
    (used : (s.labels color).UsesFacet k) (low : s.labels color k ≠ Fin.last n) :
    ∃ l, l ≠ k ∧ (∀ j, (s.labels color).UsesFacet j ↔ j = k ∨ j = l) ∧
      s.directedScore color l = -s.directedScore color k := by
  obtain ⟨l, diff, exactPorts, sign⟩ := s.pathScore_other color k ((s.pathScore_ne_zero_iff _ _).mpr used) low
  refine ⟨l, diff, fun j => (s.pathScore_ne_zero_iff _ _).symm.trans (exactPorts j), ?_⟩
  rw [directedScore, sign, mul_neg, directedScore]

def Simplex.portScore {n : Nat} (height : Nat) (s : Simplex n) (color : PointColor n) : Port n → Int
  | .facet k => if n = 0 then 0 else s.inversionDirectedScore color k
  | .up => if n < height then
      match (s.labels color).highFacet with
      | none => 0
      | some k => -s.inversionDirectedScore color k
    else 0

theorem Simplex.portScore_facet_of_pos {n : Nat} (height : Nat) (s : Simplex n) (color : PointColor n)
    (positive : n ≠ 0) (k : Fin (n+1)) :
    s.portScore height color (.facet k) = s.directedScore color k := by
  rw [portScore, ite_eq_right positive, inversionDirectedScore_eq]

theorem Simplex.portScore_up_of_highFacet {n : Nat} (height : Nat) (s : Simplex n) (color : PointColor n)
    (below : n < height) (k : Fin (n+1)) (high : (s.labels color).highFacet = some k) :
    s.portScore height color .up = -s.directedScore color k := by
  rw [portScore, ite_eq_left below, high]
  simp only [inversionDirectedScore_eq]

theorem Simplex.portScore_up_ne_zero_iff {n : Nat} (height : Nat) (s : Simplex n) (color : PointColor n) :
    s.portScore height color .up ≠ 0 ↔ n < height ∧ (s.labels color).Panchromatic := by
  by_cases below : n < height
  · rw [and_iff_right below, ← Labeling.highFacet_exists]
    cases high : (s.labels color).highFacet with
    | none => simp only [portScore, below, ↓reduceIte, high, ne_eq, not_true_eq_false, reduceCtorEq, exists_false]
    | some k =>
      rw [s.portScore_up_of_highFacet height color below k high]
      exact ⟨fun _ => ⟨k,rfl⟩, fun _ => neg_ne_zero.mpr <|
        (s.directedScore_ne_zero_iff _ _).mpr ((Labeling.highFacet_eq_some _ _).mp high).2⟩
  · simp only [portScore, below, ↓reduceIte, ne_eq, not_true_eq_false, false_and]

end

end TFNP.Kuhn
