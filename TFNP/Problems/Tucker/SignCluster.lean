import TFNP.Problems.Tucker
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Selecting a sign-covering cluster of the required size

Use one anchor and one point opposing the anchor in each coordinate,
then test which single deletion preserves sign coverage.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Lemma 4.1 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011#page=13).
-/

namespace TFNP.Tucker

def signAt (x : Instance) (p : Bits) (axis : Nat) : Bool := (x.labeling.eval p)[axis]?.getD false

theorem coversSigns_iff (x : Instance) (points : List Bits) :
    coversSigns x points = true ↔ ∀ i < x.bounds.length, ∀ sign : Bool,
      ∃ point ∈ points, signAt x point i = sign := by
  simp only [coversSigns, List.all_eq_true, List.mem_range, Bool.and_eq_true, List.any_eq_true,
    List.mem_map, Bool.not_eq_true', signAt]
  constructor
  · intro both i axis sign
    have ⟨positive, negative⟩ := both i axis
    cases sign
    · obtain ⟨_, ⟨p, mem, rfl⟩, value⟩ := negative
      exact ⟨p, mem, value⟩
    · obtain ⟨_, ⟨p, mem, rfl⟩, value⟩ := positive
      exact ⟨p, mem, value⟩
  · intro cover i axis
    obtain ⟨p, hp, ps⟩ := cover i axis true
    obtain ⟨q, hq, qs⟩ := cover i axis false
    exact ⟨⟨_, ⟨p, hp, rfl⟩, ps⟩, ⟨_, ⟨q, hq, rfl⟩, qs⟩⟩

def clusterCandidates (x : Instance) (points : List Bits) : List Bits :=
  let anchor := points.headD []
  anchor :: (List.range x.bounds.length).map fun i =>
    (points.find? fun p => signAt x p i != signAt x anchor i).getD anchor

def selectCluster (x : Instance) (points : List Bits) : List Bits :=
  let candidate := clusterCandidates x points
  let erase := (List.range candidate.length).find? fun i => coversSigns x (candidate.eraseIdx i)
  candidate.eraseIdx (erase.getD 0)

theorem selectCluster_length (x : Instance) (points : List Bits) :
    (selectCluster x points).length = x.bounds.length := by
  let candidate := clusterCandidates x points
  have count : candidate.length = x.bounds.length + 1 := by simp [candidate, clusterCandidates]
  change (candidate.eraseIdx (((List.range candidate.length).find? fun i => coversSigns x (candidate.eraseIdx i)).getD 0)).length = _
  cases found : (List.range candidate.length).find? (fun i => coversSigns x (candidate.eraseIdx i)) with
  | some erased =>
    have fits : erased < candidate.length := List.mem_range.mp (List.mem_of_find?_eq_some found)
    rw [Option.getD_some, List.length_eraseIdx_of_lt fits, count, Nat.add_sub_cancel]
  | none =>
    have fits : 0 < candidate.length := count.symm ▸ Nat.succ_pos _
    rw [Option.getD_none, List.length_eraseIdx_of_lt fits, count, Nat.add_sub_cancel]

ptime_source_postcondition selectCluster using selectCluster_length

private theorem candidates_correct {x : Instance} {points : List Bits} (nonempty : points ≠ [])
    (cover : coversSigns x points = true) :
    (∀ p ∈ clusterCandidates x points, p ∈ points) ∧ coversSigns x (clusterCandidates x points) = true := by
  let anchor := points.headD []
  have anchorMem : anchor ∈ points := by cases points <;> simp_all [anchor]
  have opponent (i : Nat) (inside : i < x.bounds.length) :
      ∃ p, (points.find? fun p => signAt x p i != signAt x anchor i) = some p := by
    obtain ⟨q, mem, value⟩ := (coversSigns_iff x points).1 cover i inside (!(signAt x anchor i))
    cases found : points.find? (fun p => signAt x p i != signAt x anchor i) with
    | some p => exact ⟨p, rfl⟩
    | none =>
      have fail := List.find?_eq_none.mp found q mem
      cases h : signAt x anchor i <;> simp_all
  constructor
  · intro p mem
    rw [clusterCandidates, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | ⟨i, inside, eq⟩
    · exact anchorMem
    · obtain ⟨q, found⟩ := opponent i (List.mem_range.mp inside)
      have same : q = p := by simpa only [anchor, found, Option.getD_some] using eq
      exact same ▸ List.mem_of_find?_eq_some found
  · apply (coversSigns_iff x _).2
    intro i inside sign
    by_cases h : signAt x anchor i = sign
    · exact ⟨anchor, List.mem_cons_self, h⟩
    · obtain ⟨q, found⟩ := opponent i inside
      have differs := List.find?_some found
      have value : signAt x q i = sign := by
        cases sign <;> cases a : signAt x anchor i <;> simp_all
      refine ⟨q, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr inside, ?_⟩), value⟩
      simp only [anchor, found, Option.getD_some]

private theorem erasable {x : Instance} {candidate : List Bits}
    (dimensions : 2 ≤ x.bounds.length) (length : candidate.length = x.bounds.length + 1)
    (cover : coversSigns x candidate = true) :
    ∃ i < candidate.length, coversSigns x (candidate.eraseIdx i) = true := by
  classical
  by_contra noRemoval
  have missing (i : Fin candidate.length) : ∃ axis : Fin x.bounds.length, ∃ sign : Bool,
      ∀ p ∈ candidate.eraseIdx i, signAt x p axis ≠ sign := by
    have failure : ¬ (∀ axis < x.bounds.length, ∀ sign : Bool,
        ∃ p ∈ candidate.eraseIdx i, signAt x p axis = sign) :=
      fun works => noRemoval ⟨i, i.isLt, (coversSigns_iff x _).2 works⟩
    push Not at failure
    obtain ⟨axis, inside, sign, absent⟩ := failure
    exact ⟨⟨axis, inside⟩, sign, absent⟩
  choose badAxis badSign absent using missing
  obtain ⟨i, j, unequal, equal⟩ := Fintype.exists_ne_map_eq_of_card_lt badAxis (by simp [length])
  have valNe : i.val ≠ j.val := fun eq => unequal (Fin.eq_of_val_eq eq)
  have shared (p : Bits) (mem : p ∈ candidate) : p ∈ candidate.eraseIdx i ∨ p ∈ candidate.eraseIdx j := by
    obtain ⟨k, found⟩ := List.getElem?_of_mem mem
    by_cases hit : k = i.val
    · exact Or.inr (List.mem_eraseIdx_iff_getElem?.mpr ⟨k, hit ▸ valNe, found⟩)
    · exact Or.inl (List.mem_eraseIdx_iff_getElem?.mpr ⟨k, hit, found⟩)
  have kept : ∃ p, p ∈ candidate.eraseIdx i ∧ p ∈ candidate.eraseIdx j := by
    have room : 2 < candidate.length := by omega
    let k := if i.val ≠ 0 ∧ j.val ≠ 0 then 0 else if i.val ≠ 1 ∧ j.val ≠ 1 then 1 else 2
    have usable : k < candidate.length ∧ k ≠ i.val ∧ k ≠ j.val := by
      dsimp [k]
      split
      · rename_i fits
        obtain ⟨left, right⟩ := fits
        omega
      · split
        · rename_i _ fits
          obtain ⟨left, right⟩ := fits
          omega
        · omega
    exact ⟨candidate[k]'usable.1,
      List.mem_eraseIdx_iff_getElem?.mpr ⟨k, usable.2.1, List.getElem?_eq_getElem usable.1⟩,
      List.mem_eraseIdx_iff_getElem?.mpr ⟨k, usable.2.2, List.getElem?_eq_getElem usable.1⟩⟩
  obtain ⟨p, left, right⟩ := kept
  have same : badSign i = badSign j := by
    have noI := absent i p left
    have noJ := absent j p right
    rw [← equal] at noJ
    generalize sign : signAt x p (badAxis i) = b at noI noJ
    cases b <;> cases bi : badSign i <;> cases bj : badSign j <;> simp_all
  obtain ⟨q, hq, sign⟩ := (coversSigns_iff x candidate).1 cover (badAxis i) (badAxis i).isLt (badSign i)
  rcases shared q hq with left | right
  · exact absent i q left sign
  · exact absent j q right (equal ▸ same ▸ sign)

theorem selectCluster_correct {x : Instance} {points : List Bits} (dimensions : 2 ≤ x.bounds.length)
    (cover : coversSigns x points = true) :
    (selectCluster x points).length = x.bounds.length ∧
      (∀ p ∈ selectCluster x points, p ∈ points) ∧ coversSigns x (selectCluster x points) = true := by
  have nonempty : points ≠ [] := by
    intro nil
    obtain ⟨p, mem, _⟩ := (coversSigns_iff x points).1 cover 0 (by omega) true
    simp [nil] at mem
  let candidate := clusterCandidates x points
  have length : candidate.length = x.bounds.length + 1 := by simp [candidate, clusterCandidates]
  obtain ⟨subset, all⟩ := candidates_correct nonempty cover
  obtain ⟨i, hi, wins⟩ := erasable dimensions length all
  cases found : (List.range candidate.length).find? (fun k => coversSigns x (candidate.eraseIdx k)) with
  | none =>
    have failed := List.find?_eq_none.mp found i (List.mem_range.mpr hi)
    simp [wins] at failed
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some found)
    simpa only [selectCluster, ← show candidate = clusterCandidates x points from rfl, found, Option.getD_some]
      using And.intro (show (candidate.eraseIdx j).length = x.bounds.length by rw [List.length_eraseIdx_of_lt hj, length]; omega)
        (And.intro (fun p mem => subset p (List.mem_of_mem_eraseIdx mem)) (List.find?_some found))

theorem signCluster_solution {x : Instance} {variant : Variant} {points : List Bits}
    (valid : x.valid variant = true) (usesSigns : variant.usesSigns = true)
    (count : points.length = x.bounds.length) (inside : ∀ p ∈ points, pointValid x p = true)
    (nearby : ∀ p ∈ points, ∀ q ∈ points, near x p q = true) (cover : coversSigns x points = true) :
    IsSolution variant x (.signCluster points) := by
  have structureOK := valid
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at structureOK
  have slotPositive : 1 ≤ x.slotWidth := by
    have folds (bounds : List Nat) (width : Nat) :
        width ≤ bounds.foldl (fun w k => max w (LinearSystem.magnitudeWidth k).length) width := by
      induction bounds generalizing width with
      | nil => exact le_rfl
      | cons _ rest ih => exact (le_max_left ..).trans (ih _)
    exact folds x.bounds 1
  have size : points.length ≤ x.labeling.inputWidth := by
    rw [count, structureOK.1.2]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.bounds.length slotPositive
  have encoded := listEncodingSize_bound (fun p : Bits => 4 * p.length + 1) points (4 * x.labeling.inputWidth + 1)
    (fun p hp => by have pw := (Bool.and_eq_true_iff.mp (inside p hp)).1; simp [beq_iff_eq.mp pw])
  have cutoff : (Answer.signCluster points).encodedLength ≤ x.cutoff := by
    have scaled := Nat.mul_le_mul_right (3 + (4 * x.labeling.inputWidth + 1)) size
    simp only [Answer.encodedLength, Instance.cutoff]
    nlinarith
  have checkedPoints := List.all_eq_true.mpr inside
  have checkedDistances : points.all (fun p => points.all (near x p)) = true :=
    List.all_eq_true.mpr fun p hp => List.all_eq_true.mpr (nearby p hp)
  simp [IsSolution, checkWith, valid, cutoff, usesSigns, count, cover, checkedPoints, checkedDistances]

end TFNP.Tucker
