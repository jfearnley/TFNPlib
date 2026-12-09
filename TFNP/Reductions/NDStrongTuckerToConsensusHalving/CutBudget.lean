import Mathlib.Tactic

/-!
# Cut budgets for disjoint groups of intervals

Each circuit copy requires a prescribed number of cuts. Every copy with
additional cuts consumes one of the remaining cuts. The counting argument
applies to cut lists that may contain repeated locations.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Claims 9–11 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011#page=24).
-/

namespace TFNP.NDStrongTucker

theorem countP_le_of_imp {α : Type} {p q : α → Bool} (points : List α)
    (implies : ∀ x ∈ points, p x = true → q x = true) : points.countP p ≤ points.countP q := by
  induction points with
  | nil => simp
  | cons x rest ih =>
    have later := ih fun y mem => implies y (List.mem_cons_of_mem _ mem)
    by_cases yes : p x = true
    · simp [yes, implies x List.mem_cons_self yes, later]
    · cases hit : q x <;> simp [yes, hit] <;> omega

theorem countP_disjoint_or {α : Type} {p q : α → Bool} (points : List α)
    (disjoint : ∀ x ∈ points, p x = true → q x = false) :
    points.countP (fun x => p x || q x) = points.countP p + points.countP q := by
  induction points with
  | nil => rfl
  | cons x rest ih =>
    have later := ih fun y mem => disjoint y (List.mem_cons_of_mem _ mem)
    by_cases inP : p x = true
    · have notQ := disjoint x List.mem_cons_self inP
      simp [inP, notQ, later]
      omega
    · cases inQ : q x with
      | false => simp [inP, inQ, later]
      | true => simp [inP, inQ, later]; omega

theorem countP_partition {α : Type} {p q : α → Bool} (points : List α)
    (subset : ∀ x ∈ points, p x = true → q x = true) :
    points.countP q = points.countP p + points.countP (fun x => q x && !p x) := by
  have covers : points.countP q = points.countP (fun x => p x || (q x && !p x)) := by
    apply List.countP_congr
    intro x member
    cases hp : p x <;> simp [hp, subset x member]
  refine covers.trans (countP_disjoint_or points ?_)
  intro x _ hp
  simp [hp]

theorem countP_union {α : Type} (regions : List (α → Bool)) (points : List α)
    (disjoint : regions.Pairwise (fun p q => ∀ x, p x = true → q x = false)) :
    points.countP (fun x => regions.any (fun contains => contains x)) =
      (regions.map fun contains => points.countP contains).sum := by
  induction regions with
  | nil => simp
  | cons first rest ih =>
    have ⟨apart, restOK⟩ := List.pairwise_cons.mp disjoint
    have separate (x : α) (_ : x ∈ points) (inside : first x = true) :
        rest.any (fun contains => contains x) = false := by
      have absent : ¬ rest.any (fun contains => contains x) = true := by
        rw [List.any_eq_true]
        rintro ⟨contains, mem, yes⟩
        simp [apart contains mem x inside] at yes
      exact Bool.eq_false_iff.mpr absent
    simp only [List.any_cons, List.map_cons, List.sum_cons, countP_disjoint_or points separate, ih restOK]

theorem all_one_of_sum_le_length (counts : List Nat) (positive : ∀ c ∈ counts, 1 ≤ c)
    (total : counts.sum ≤ counts.length) : ∀ c ∈ counts, c = 1 := by
  have sum_ge (xs : List Nat) (min : ∀ k ∈ xs, 1 ≤ k) : xs.length ≤ xs.sum := by
    induction xs with
    | nil => simp
    | cons k rest ih =>
      have first := min k List.mem_cons_self
      have later := ih (fun n member => min n (List.mem_cons_of_mem _ member))
      simp only [List.length_cons, List.sum_cons]
      omega
  induction counts with
  | nil => simp
  | cons first rest ih =>
    have firstPos := positive first List.mem_cons_self
    have tailPos n (mem : n ∈ rest) := positive n (List.mem_cons_of_mem _ mem)
    have tailMin := sum_ge rest tailPos
    simp only [List.length_cons, List.sum_cons] at total
    have firstOne : first = 1 := by omega
    have tailFits : rest.sum ≤ rest.length := by omega
    intro n member
    exact (List.mem_cons.mp member).elim (fun eq => eq ▸ firstOne) (ih tailPos tailFits n)

private theorem sum_indicators_le_one {α : Type} (regions : List (α → Bool)) (point : α)
    (disjoint : regions.Pairwise (fun p q => ∀ x, p x = true → q x = false)) :
    (regions.map (fun region => if region point then 1 else 0)).sum ≤ 1 := by
  induction regions with
  | nil => simp
  | cons first rest ih =>
    have ⟨noPair, restOK⟩ := List.pairwise_cons.mp disjoint
    cases inFirst : first point with
    | false => simpa only [List.map_cons, List.sum_cons, inFirst, Bool.false_eq_true, ↓reduceIte, zero_add] using ih restOK
    | true =>
      have zeros : rest.map (fun region => if region point then 1 else 0) = List.replicate rest.length 0 := by
        apply List.eq_replicate_iff.mpr
        refine ⟨List.length_map _, ?_⟩
        rintro _ mem
        obtain ⟨region, present, rfl⟩ := List.mem_map.mp mem
        simp [noPair region present point inFirst]
      simp [inFirst, zeros]

theorem sum_occupancies_le {α : Type} (regions : List (α → Bool)) (points : List α)
    (disjoint : regions.Pairwise (fun p q => ∀ x, p x = true → q x = false)) :
    (regions.map fun region => points.countP region).sum ≤ points.length := by
  induction points with
  | nil => simp [List.map_const', List.sum_replicate]
  | cons point rest ih =>
    have expand : (regions.map fun region => (point :: rest).countP region).sum =
        (regions.map fun region => if region point then 1 else 0).sum + (regions.map fun region => rest.countP region).sum := by
      clear disjoint ih
      induction regions with
      | nil => simp
      | cons region tail ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        cases hit : region point <;> simp [hit] <;> omega
    have first := sum_indicators_le_one regions point disjoint
    rw [expand, List.length_cons]
    omega

theorem surplus_occupancy_count (required allowance : Nat) (counts : List Nat)
    (minimum : ∀ count ∈ counts, required ≤ count)
    (budget : counts.sum ≤ counts.length * required + allowance) :
    counts.countP (fun count => required < count) ≤ allowance := by
  have accounting : counts.countP (fun count => required < count) + counts.length * required ≤ counts.sum := by
    clear budget
    induction counts with
    | nil => simp
    | cons count rest ih =>
      have atLeast := minimum count List.mem_cons_self
      have others := ih (fun n hn => minimum n (List.mem_cons_of_mem _ hn))
      by_cases extra : required < count <;> simp [extra, Nat.succ_mul] <;> omega
  omega

end TFNP.NDStrongTucker
