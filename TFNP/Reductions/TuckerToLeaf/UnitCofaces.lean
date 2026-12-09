import Mathlib.Data.List.Chain
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.InsertIdx
import Mathlib.Algebra.Order.BigOperators.Group.List
import TFNP.Problems.Tucker

/-!
# Enumerating cofaces of a Kuhn chain

A full-dimensional coface has one coordinate increment between
consecutive vertices. Consequently, a missing vertex can be recovered
by changing one axis of an adjacent vertex. The enumeration considers
every insertion position and every axis, independently of the side
lengths of the grid.
-/

namespace TFNP.Tucker

abbrev LatticePoint := List Nat
abbrev LatticeFace := List LatticePoint

/-- Strict coordinatewise order on equally wide points. -/
def PointBelow (p q : LatticePoint) : Prop := List.Forall₂ (· ≤ ·) p q ∧ p ≠ q

private theorem sum_le_of_coords_le {p q : LatticePoint} (below : List.Forall₂ (· ≤ ·) p q) :
    p.sum ≤ q.sum := by
  induction below with
  | nil => simp
  | cons head tail ih => exact Nat.add_le_add head ih

private theorem eq_of_coords_le_of_sum_eq {p q : LatticePoint} (below : List.Forall₂ (· ≤ ·) p q)
    (total : p.sum = q.sum) : p = q := by
  induction below with
  | nil => rfl
  | @cons a b p q head tail ih =>
    have le := sum_le_of_coords_le tail
    simp only [List.sum_cons] at total
    have same : a = b := by omega
    exact congrArg₂ List.cons same (ih (by omega))

theorem PointBelow.sum_lt {p q : LatticePoint} (below : PointBelow p q) : p.sum < q.sum :=
  lt_of_le_of_ne (sum_le_of_coords_le below.1) (fun h => below.2 (eq_of_coords_le_of_sum_eq below.1 h))

private theorem points_one_step {p q : LatticePoint} (below : List.Forall₂ (· ≤ ·) p q)
    (step : q.sum = p.sum + 1) :
    ∃ axis, axis < p.length ∧ axis < q.length ∧
      q = p.modify axis (· + 1) ∧ p = q.modify axis (· - 1) := by
  induction below with
  | nil => simp at step
  | @cons a b p q head tail ih =>
    simp only [List.sum_cons] at step
    have ordered := sum_le_of_coords_le tail
    by_cases same : a = b
    · obtain ⟨i, pFits, qFits, next, prev⟩ := ih (by omega)
      refine ⟨i + 1, by simpa using pFits, by simpa using qFits, ?_, ?_⟩
      · simp [same, ← next]
      · simp [same, ← prev]
    · have added : b = a + 1 := by omega
      have unchanged := eq_of_coords_le_of_sum_eq tail (by omega)
      exact ⟨0, by simp, by simp, by simp [added, unchanged], by simp [added, unchanged]⟩

/-- A rise of two within a unit cell increments exactly two different coordinates. -/
theorem points_two_steps {p q : LatticePoint}
    (below : List.Forall₂ (fun a b => a ≤ b ∧ b ≤ a + 1) p q) (steps : q.sum = p.sum + 2) :
    ∃ (first second : Nat), first < p.length ∧ second < p.length ∧ first ≠ second ∧
      q = (p.modify first (· + 1)).modify second (· + 1) := by
  induction below with
  | nil => simp at steps
  | @cons a b p q head tail ih =>
    simp only [List.sum_cons] at steps
    by_cases equal : a = b
    · obtain ⟨i, j, hi, hj, ne, add⟩ := ih (by omega)
      refine ⟨i+1, j+1, by simpa using hi, by simpa using hj, by omega, ?_⟩
      simp [equal, add]
    · have incr : b = a + 1 := by omega
      have tailOrder : List.Forall₂ (· ≤ ·) p q := tail.imp (fun _ _ h => h.1)
      obtain ⟨i, hi, _, add, _⟩ := points_one_step tailOrder (by omega)
      refine ⟨0, i+1, by simp, by simpa using hi, by omega, ?_⟩
      simp [incr, add]

theorem PointBelow.bump (point : LatticePoint) {axis : Nat} (fits : axis < point.length) :
    PointBelow point (point.modify axis (· + 1)) := by
  constructor
  · apply List.forall₂_of_length_eq_of_get (by simp)
    intro i before hi
    change point[i]'before ≤ (point.modify axis (· + 1))[i]'hi
    rw [List.getElem_modify _ _ _ _ hi]
    split <;> omega
  · intro eq
    have v := getElem_congr_coll (i := axis) (w := fits) eq
    rw [List.getElem_modify_eq] at v
    omega

/-- A two-step rise across a unit square can be split by incrementing either moving axis. -/
theorem point_between_two_steps {p q : LatticePoint} {a b : Nat} (aFit : a < p.length) (bFit : b < p.length)
    (different : a ≠ b) (built : q = (p.modify a (· + 1)).modify b (· + 1)) (rise : q.sum = p.sum + 2) :
    ∀ r, PointBelow p r ∧ PointBelow r q ↔ r = p.modify a (· + 1) ∨ r = p.modify b (· + 1) := by
  intro r
  constructor
  · rintro ⟨left, right⟩
    have lo := left.sum_lt
    have hi := right.sum_lt
    obtain ⟨axis, fits, _, add, _⟩ := points_one_step left.1 (by omega)
    by_cases first : axis = a
    · exact Or.inl (first ▸ add)
    by_cases second : axis = b
    · exact Or.inr (second ▸ add)
    have rFit : axis < r.length := left.1.length_eq ▸ fits
    have qFit : axis < q.length := right.1.length_eq ▸ rFit
    have atR : r[axis] = p[axis] + 1 := by simp only [add, List.getElem_modify_eq]
    have atQ : q[axis] = p[axis] := by
      simp only [built, List.getElem_modify_ne _ _ (Ne.symm first), List.getElem_modify_ne _ _ (Ne.symm second)]
    have impossible := right.1.get rFit qFit
    change r[axis] ≤ q[axis] at impossible
    omega
  · rintro (rfl | rfl)
    · exact ⟨PointBelow.bump p aFit, built.symm ▸ PointBelow.bump _ (by simpa using bFit)⟩
    · rw [List.modify_modify_ne _ _ _ different] at built
      exact ⟨PointBelow.bump p bFit, built.symm ▸ PointBelow.bump _ (by simpa using aFit)⟩

/-- The total rise in coordinate sum bounds the number of steps of a chain. Equality
    forces every consecutive pair to differ by exactly one coordinate increment. -/
private theorem strict_rank_budget (ranks : List Nat) (increasing : ranks.IsChain (· < ·)) :
    ranks.headD 0 + (ranks.length - 1) ≤ ranks.getLastD 0 ∧
      (ranks.getLastD 0 ≤ ranks.headD 0 + (ranks.length - 1) → ranks.IsChain (fun a b => b = a + 1)) := by
  induction ranks with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b tail =>
      obtain ⟨first, rest⟩ := List.isChain_cons_cons.mp increasing
      obtain ⟨lower, exactSteps⟩ := ih rest
      have lastSame : (a :: b :: tail).getLastD 0 = (b :: tail).getLastD 0 := by cases tail <;> rfl
      simp only [List.headD_cons, List.length_cons, Nat.add_sub_cancel] at lower exactSteps ⊢
      rw [lastSame]
      refine ⟨by omega, fun budget => List.isChain_cons_cons.mpr ⟨by omega, exactSteps (by omega)⟩⟩

private theorem face_rank_budget (face : LatticeFace) (ordered : face.IsChain PointBelow) :
    (face.headD []).sum + (face.length - 1) ≤ (face.getLastD []).sum ∧
      ((face.getLastD []).sum ≤ (face.headD []).sum + (face.length - 1) →
        face.IsChain (fun a b => b.sum = a.sum + 1)) := by
  have increasing : (face.map List.sum).IsChain (· < ·) :=
    (List.isChain_map List.sum).mpr (ordered.imp (fun _ _ h => h.sum_lt))
  have lastRank : (face.map List.sum).getLastD 0 = (face.getLastD []).sum :=
    List.getLastD_map (f := List.sum) (l := face) (a := [])
  have headRank : (face.map List.sum).headD 0 = (face.headD []).sum :=
    List.headD_map (f := List.sum) (l := face) (a := [])
  have budget := strict_rank_budget _ increasing
  rw [List.length_map, lastRank, headRank, List.isChain_map] at budget
  exact budget

theorem rank_span_ge_dimension (face : LatticeFace) (ordered : face.IsChain PointBelow) :
    (face.headD []).sum + (face.length - 1) ≤ (face.getLastD []).sum :=
  (face_rank_budget face ordered).1

theorem unitSteps_of_rank_budget (face : LatticeFace) (ordered : face.IsChain PointBelow)
    (budget : (face.getLastD []).sum ≤ (face.headD []).sum + (face.length - 1)) :
    face.IsChain (fun a b => b.sum = a.sum + 1) := (face_rank_budget face ordered).2 budget

def extensionAnchor (face : LatticeFace) (i : Nat) : LatticePoint :=
  if i = 0 then face.headD [] else face[i - 1]?.getD []

/-- Candidate cofaces paired with the position of their inserted vertex. -/
def unitCofaceCandidates (face : LatticeFace) : List (LatticeFace × Nat) :=
  (List.range (face.length + 1)).flatMap fun i =>
    let anchor := extensionAnchor face i
    (List.range anchor.length).map fun axis =>
      let point := if i = 0 then anchor.modify axis (· - 1) else anchor.modify axis (· + 1)
      (face.insertIdx i point, i)

theorem unitCofaceCandidates_singleton (p : LatticePoint) : unitCofaceCandidates [p] =
    (List.range p.length).map (fun i => ([p.modify i (· - 1), p], 0)) ++
    (List.range p.length).map (fun i => ([p, p.modify i (· + 1)], 1)) := by
  simp [unitCofaceCandidates, extensionAnchor, show List.range 2 = [0, 1] from rfl]

theorem unitCofaceCandidate_erase {face higher : LatticeFace} {i : Nat}
    (member : (higher, i) ∈ unitCofaceCandidates face) : i < higher.length ∧ higher.eraseIdx i = face := by
  obtain ⟨position, inRange, member⟩ := List.mem_flatMap.mp member
  obtain ⟨axis, _, eq⟩ := List.mem_map.mp member
  have fits : position ≤ face.length := Nat.lt_succ_iff.mp (List.mem_range.mp inRange)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  rw [List.length_insertIdx_of_le_length fits, List.eraseIdx_insertIdx_self]
  exact ⟨Nat.lt_succ_of_le fits, rfl⟩

/-- Every coface meeting the rank budget occurs in the bounded enumeration at its facet index. -/
theorem mem_unitCofaceCandidates_erase {higher : LatticeFace} (long : 2 ≤ higher.length)
    (ordered : higher.IsChain PointBelow)
    (budget : (higher.getLastD []).sum ≤ (higher.headD []).sum + (higher.length - 1))
    (i : Nat) (fits : i < higher.length) : (higher, i) ∈ unitCofaceCandidates (higher.eraseIdx i) := by
  let face := higher.eraseIdx i
  have count : face.length + 1 = higher.length := by rw [List.length_eraseIdx_of_lt fits]; omega
  have orderedAt := List.isChain_iff_getElem.mp ordered
  have unitAt := List.isChain_iff_getElem.mp (unitSteps_of_rank_budget higher ordered budget)
  have memberOfAxis (axis : Nat) (inRange : axis < (extensionAnchor face i).length)
      (atPoint : (if i = 0 then (extensionAnchor face i).modify axis (· - 1)
        else (extensionAnchor face i).modify axis (· + 1)) = higher[i]) :
      (higher, i) ∈ unitCofaceCandidates face := by
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_range.mpr (count ▸ fits), List.mem_map.mpr ⟨axis, List.mem_range.mpr inRange, ?_⟩⟩
    change (higher.eraseIdx i |>.insertIdx i (if i = 0 then (extensionAnchor face i).modify axis (· - 1)
      else (extensionAnchor face i).modify axis (· + 1)), i) = (higher, i)
    rw [atPoint, List.insertIdx_eraseIdx_getElem fits]
  cases i with
  | zero =>
    have length : 1 < higher.length := by omega
    obtain ⟨axis, _, axisFits, _, predecessor⟩ := points_one_step (orderedAt 0 length).1 (unitAt 0 length)
    have anchor : extensionAnchor (higher.eraseIdx 0) 0 = higher[1] := by
      cases higher with
      | nil => simp at length
      | cons a rest =>
        cases rest with
        | nil => simp at length
        | cons b tail => rfl
    refine memberOfAxis axis ?_ ?_
    · exact anchor.symm ▸ axisFits
    · change extensionAnchor face 0 = higher[1] at anchor
      simpa only [anchor, ↓reduceIte] using predecessor.symm
  | succ j =>
    obtain ⟨axis, axisFits, _, successor, _⟩ := points_one_step (orderedAt j fits).1 (unitAt j fits)
    have jFits : j < (higher.eraseIdx (j + 1)).length := by rw [List.length_eraseIdx_of_lt fits]; omega
    have anchor : extensionAnchor (higher.eraseIdx (j + 1)) (j + 1) = higher[j]'(by omega) := by
      simp only [extensionAnchor, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        List.getElem?_eq_getElem jFits, Option.getD_some]
      exact List.getElem_eraseIdx_of_lt jFits (Nat.lt_succ_self j)
    refine memberOfAxis axis ?_ ?_
    · exact anchor.symm ▸ axisFits
    · change extensionAnchor face (j + 1) = higher[j]'(by omega) at anchor
      simpa only [anchor, Nat.succ_ne_zero, ↓reduceIte] using successor.symm

end TFNP.Tucker
