import Mathlib.Data.List.Chain
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import TFNP.Problems.Tucker

/-!
# Alternating facets in the Tucker parity graph

Read the signs of the vertices after sorting them by label magnitude. An
alternating simplex has one facet of each sign, obtained by deleting an
endpoint. In a nonalternating simplex, an equal-sign adjacent pair forces
every alternating facet to omit one of its two vertices. Those two
deletions give the same sign sequence.

## References

Prescott and Su, Sections 2 and 3 of
[A constructive proof of Ky Fan's generalization of Tucker's lemma](https://doi.org/10.1016/j.jcta.2004.12.005).
-/

namespace TFNP.Tucker

def alternatingFrom : Bool → List Bool → Bool
  | _, [] => true
  | first, sign :: rest => (sign == first) && alternatingFrom (!first) rest

private theorem bool_ne_iff (a b : Bool) : a ≠ b ↔ b = !a := by
  cases a <;> cases b <;> decide

theorem alternatingFrom_iff (first : Bool) (signs : List Bool) :
    alternatingFrom first signs = true ↔
      (∀ s ∈ signs.head?, s = first) ∧ signs.IsChain (· ≠ ·) := by
  induction signs generalizing first with
  | nil => simp [alternatingFrom]
  | cons sign rest ih =>
    rw [alternatingFrom, Bool.and_eq_true, beq_iff_eq, ih, List.isChain_cons]
    simp only [List.head?_cons, Option.mem_some_iff]
    constructor
    · rintro ⟨rfl, h, chain⟩
      exact ⟨fun _ hs => hs.symm, fun s hs => (bool_ne_iff sign s).mpr (h s hs), chain⟩
    · rintro ⟨starts, h, chain⟩
      have same := starts sign rfl
      subst first
      exact ⟨rfl, fun s hs => (bool_ne_iff sign s).mp (h s hs), chain⟩

/-- Indices of vertices whose removal leaves a facet alternating from `first`. -/
def alternatingFacets (first : Bool) (signs : List Bool) : List Nat :=
  (List.range signs.length).filter fun i => alternatingFrom first (signs.eraseIdx i)

theorem mem_alternatingFacets (first : Bool) (signs : List Bool) (i : Nat) :
    i ∈ alternatingFacets first signs ↔ i < signs.length ∧ alternatingFrom first (signs.eraseIdx i) = true := by
  simp [alternatingFacets]

theorem alternatingFacets_nodup (first : Bool) (signs : List Bool) : (alternatingFacets first signs).Nodup :=
  List.Nodup.filter _ List.nodup_range

private theorem erase_pair_same {signs : List Bool} {j : Nat} (next : j + 1 < signs.length)
    (equal : signs[j]'(by omega) = signs[j + 1]) : signs.eraseIdx j = signs.eraseIdx (j + 1) := by
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt (by omega), List.length_eraseIdx_of_lt next]
  · intro k h₁ h₂
    rcases lt_trichotomy k j with before | rfl | after
    · rw [List.getElem_eraseIdx_of_lt h₁ before, List.getElem_eraseIdx_of_lt h₂ (by omega)]
    · rw [List.getElem_eraseIdx_of_ge h₁ le_rfl, List.getElem_eraseIdx_of_lt h₂ (by omega)]
      exact equal.symm
    · rw [List.getElem_eraseIdx_of_ge h₁ (by omega), List.getElem_eraseIdx_of_ge h₂ (by omega)]

private theorem erase_hits_equal_pair {signs : List Bool} {i j : Nat} (fits : i < signs.length)
    (next : j + 1 < signs.length) (equal : signs[j]'(by omega) = signs[j + 1])
    (chain : (signs.eraseIdx i).IsChain (· ≠ ·)) : i = j ∨ i = j + 1 := by
  rw [List.isChain_iff_getElem] at chain
  have length := List.length_eraseIdx_of_lt fits
  by_cases early : i < j
  · have adjacent := chain (j - 1) (by omega)
    have val : j - 1 + 1 = j := by omega
    rw [List.getElem_eraseIdx_of_ge (by omega) (by omega), List.getElem_eraseIdx_of_ge (by omega) (by omega)] at adjacent
    exact False.elim (adjacent (by simpa only [val] using equal))
  by_cases late : j + 1 < i
  · have adjacent := chain j (by omega)
    rw [List.getElem_eraseIdx_of_lt (by omega) (by omega), List.getElem_eraseIdx_of_lt (by omega) late] at adjacent
    exact False.elim (adjacent equal)
  omega

/-- A nonalternating sequence with an alternating facet has exactly two facets of that sign. -/
theorem alternatingFacets_of_not_chain {first : Bool} {signs : List Bool}
    (notChain : ¬ signs.IsChain (· ≠ ·)) (inhabited : alternatingFacets first signs ≠ []) :
    ∃ j, (alternatingFacets first signs).Perm [j, j + 1] := by
  obtain ⟨j, next, equal⟩ := List.exists_not_getElem_of_not_isChain notChain
  have eq : signs[j]'(by omega) = signs[j + 1] := not_ne_iff.mp equal
  obtain ⟨i, found⟩ := List.exists_mem_of_ne_nil _ inhabited
  have facet : alternatingFrom first (signs.eraseIdx i) = true := (mem_alternatingFacets _ _ _).mp found |>.2
  have missing := erase_hits_equal_pair ((mem_alternatingFacets _ _ _).mp found).1 next eq
    ((alternatingFrom_iff _ _).mp facet).2
  have eraseEq := erase_pair_same next eq
  have atLeft : alternatingFrom first (signs.eraseIdx j) = true := by
    rcases missing with rfl | rfl
    · exact facet
    · rwa [eraseEq]
  refine ⟨j, List.perm_ext_iff_of_nodup (alternatingFacets_nodup _ _) (by simp) |>.mpr ?_⟩
  intro k
  rw [mem_alternatingFacets]
  constructor
  · rintro ⟨within, okay⟩
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      erase_hits_equal_pair within next eq ((alternatingFrom_iff _ _).mp okay).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · exact ⟨by omega, atLeft⟩
    · exact ⟨next, eraseEq ▸ atLeft⟩

private theorem erase_interior_breaks_chain {signs : List Bool} {i : Nat} (positive : 0 < i)
    (next : i + 1 < signs.length) (chain : signs.IsChain (· ≠ ·)) : ¬(signs.eraseIdx i).IsChain (· ≠ ·) := by
  have length := List.length_eraseIdx_of_lt (l := signs) (i := i) (by omega)
  rw [List.isChain_iff_getElem] at chain ⊢
  intro after
  have first := chain (i - 1) (by omega)
  have last := chain i next
  have middle : i - 1 + 1 = i := by omega
  have adjacent := after (i - 1) (by omega)
  rw [List.getElem_eraseIdx_of_lt (by omega) (by omega), List.getElem_eraseIdx_of_ge (by omega) (by omega)] at adjacent
  have trueMiddle : signs[i - 1 + 1]'(by omega) = signs[i] := getElem_congr_idx middle
  have trueLast : signs[(i - 1 + 1) + 1]'(by omega) = signs[i + 1] :=
    getElem_congr_idx (congrArg (· + 1) middle)
  rw [trueMiddle] at first
  rw [trueLast] at adjacent
  have equal (a b c : Bool) : a ≠ b → b ≠ c → a = c := by
    cases a <;> cases b <;> cases c <;> decide
  exact adjacent (equal _ _ _ first last)

/-- Deleting from an alternating sequence gives one facet of each requested sign. -/
theorem alternatingFacets_of_chain {first : Bool} {signs : List Bool} (long : 2 ≤ signs.length)
    (chain : signs.IsChain (· ≠ ·)) :
    alternatingFacets first signs =
      [if signs.headD false = first then signs.length - 1 else 0] := by
  let last := signs.length - 1
  have lastFits : last < signs.length := by omega
  have ends : ∀ i ∈ alternatingFacets first signs, i = 0 ∨ i = last := by
    intro i member
    obtain ⟨fits, good⟩ := (mem_alternatingFacets _ _ _).mp member
    by_contra no
    exact erase_interior_breaks_chain (by omega) (by omega) chain ((alternatingFrom_iff _ _).mp good).2
  obtain ⟨a, b, tail, rfl⟩ : ∃ a b tail, signs = a :: b :: tail := by
    cases signs with
    | nil => simp at long
    | cons a rest => cases rest with
      | nil => simp at long
      | cons b tail => exact ⟨a, b, tail, rfl⟩
  have chainTail := (List.isChain_cons_cons.mp chain).2
  have opposite := (List.isChain_cons_cons.mp chain).1
  have atZero : 0 ∈ alternatingFacets first (a :: b :: tail) ↔ b = first := by
    rw [mem_alternatingFacets, List.eraseIdx_cons_zero, alternatingFrom_iff]
    simp [chainTail]
  have lastEq : (a :: b :: tail).eraseIdx last = a :: (b :: tail).dropLast := by
    simp only [last, List.eraseIdx_length_sub_one]
    rfl
  have atLast : last ∈ alternatingFacets first (a :: b :: tail) ↔ a = first := by
    rw [mem_alternatingFacets, lastEq, alternatingFrom_iff]
    have shorter := chain.dropLast
    have eqDrop : (a :: b :: tail).dropLast = a :: (b :: tail).dropLast := rfl
    rw [eqDrop] at shorter
    simp only [lastFits, true_and, List.head?_cons, Option.mem_some_iff, shorter, and_true]
    exact ⟨fun h => h a rfl, fun h _ same => same.symm.trans h⟩
  have mem : ∀ i, i ∈ alternatingFacets first (a :: b :: tail) ↔
      i ∈ [if a = first then last else 0] := by
    intro i
    simp only [List.mem_singleton]
    by_cases sign : a = first
    · have other : b ≠ first := by intro e; exact opposite (sign.trans e.symm)
      constructor
      · intro h
        rw [ite_eq_left sign]
        rcases ends i h with rfl | atEnd
        · exact (other (atZero.mp h)).elim
        · exact atEnd
      · simpa only [ite_eq_left sign] using fun h : i = last => h ▸ atLast.mpr sign
    · have other : b = first := by cases a <;> cases b <;> cases first <;> simp_all
      constructor
      · intro h
        rw [ite_eq_right sign]
        rcases ends i h with atStart | rfl
        · exact atStart
        · exact (sign (atLast.mp h)).elim
      · simpa only [ite_eq_right sign] using fun h : i = 0 => h ▸ atZero.mpr other
  have perm := (List.perm_ext_iff_of_nodup (alternatingFacets_nodup first (a :: b :: tail)) (List.nodup_singleton _)).mpr mem
  exact List.perm_singleton.mp perm

end TFNP.Tucker
