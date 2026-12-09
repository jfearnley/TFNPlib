import TFNP.Problems.StrongSperner

/-!
# Extracting a bounded sign-covering witness

A family of mutually close points that exhibits both signs in every
coordinate contains a witness with at most two points per coordinate.
For each coordinate, retain one point of each sign.
-/

namespace TFNP.StrongSperner

theorem covers_iff (x : Instance) (points : List Point) :
    covers x.axes (points.map x.signs) = true ↔
      ∀ i < x.axes.length,
        (∃ p ∈ points, (x.signs p)[i]?.getD false = true) ∧
        (∃ p ∈ points, (x.signs p)[i]?.getD false = false) := by
  simp only [covers, List.all_eq_true, List.mem_range, Bool.and_eq_true, List.any_eq_true,
    List.mem_map, Bool.not_eq_true']
  constructor
  · intro h i hi
    obtain ⟨⟨_, ⟨p, hp, rfl⟩, plus⟩, ⟨_, ⟨q, hq, rfl⟩, minus⟩⟩ := h i hi
    exact ⟨⟨p, hp, plus⟩, ⟨q, hq, minus⟩⟩
  · intro h i hi
    obtain ⟨⟨p, hp, plus⟩, ⟨q, hq, minus⟩⟩ := h i hi
    exact ⟨⟨x.signs p, ⟨p, hp, rfl⟩, plus⟩, ⟨x.signs q, ⟨q, hq, rfl⟩, minus⟩⟩

private def pointWithSign (labelled : List (Point × Bits)) (i : Nat) (positive : Bool) : Option Point :=
  (labelled.find? (fun p => p.2[i]?.getD false == positive)).map Prod.fst

/-- Retain one witness of each sign per coordinate. Evaluate each point's
label once and reuse it across the coordinate searches. -/
def trimPoints (input : Instance × List Point) : List Point :=
  let labelled := input.2.map fun p => (p, input.1.signs p)
  (List.range input.1.axes.length).flatMap fun i =>
    [true, false].filterMap (pointWithSign labelled i)

private theorem pointWithSign_spec (x : Instance) (points : List Point) (i : Nat) (b : Bool)
    {p : Point} (picked : pointWithSign (points.map fun p => (p, x.signs p)) i b = some p) :
    p ∈ points ∧ (x.signs p)[i]?.getD false = b := by
  unfold pointWithSign at picked
  cases eq : (points.map fun q => (q, x.signs q)).find? (fun q => q.2[i]?.getD false == b) with
  | none => simp [eq] at picked
  | some pair =>
    obtain ⟨matched, pre, post, split, _⟩ := List.find?_eq_some_iff_append.mp eq
    have occurs : pair ∈ points.map (fun q => (q, x.signs q)) := by
      rw [split]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp occurs
    simp only [eq, Option.map_some, Option.some.injEq] at picked
    subst p
    exact ⟨hq, beq_iff_eq.mp matched⟩

private theorem pointWithSign_exists (x : Instance) (points : List Point) (i : Nat) (b : Bool)
    (available : ∃ p ∈ points, (x.signs p)[i]?.getD false = b) :
    ∃ p, pointWithSign (points.map fun p => (p, x.signs p)) i b = some p := by
  obtain ⟨p, hp, s⟩ := available
  have someResult : ((points.map fun q => (q, x.signs q)).find?
      (fun q => q.2[i]?.getD false == b)).isSome :=
    List.find?_isSome.mpr ⟨(p, x.signs p), List.mem_map.mpr ⟨p, hp, rfl⟩, beq_iff_eq.mpr s⟩
  unfold pointWithSign
  cases eq : (points.map fun q => (q, x.signs q)).find? (fun q => q.2[i]?.getD false == b) with
  | none => simp [eq] at someResult
  | some pair => exact ⟨pair.1, rfl⟩

theorem trimPoints_subset (x : Instance) (points : List Point) : trimPoints (x, points) ⊆ points := by
  intro p hp
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨b, _, selected⟩ := List.mem_filterMap.mp hi
  exact (pointWithSign_spec x points i b selected).1

theorem trimPoints_length (x : Instance) (points : List Point) :
    (trimPoints (x, points)).length ≤ 2 * x.axes.length := by
  let labelled := points.map fun p => (p, x.signs p)
  have bound (is : List Nat) :
      (is.flatMap (fun i => [true, false].filterMap (pointWithSign labelled i))).length ≤ 2 * is.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have atMost := List.length_filterMap_le (pointWithSign labelled i) [true, false]
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at atMost ⊢
      omega
  simpa only [trimPoints, List.length_range, labelled] using bound (List.range x.axes.length)

theorem trimPoints_correct (x : Instance) (points : List Point)
    (valid : x.valid = true) (inside : ∀ p ∈ points, x.validPoint p = true)
    (cell : ∀ p ∈ points, ∀ q ∈ points, close p q = true)
    (spread : covers x.axes (points.map x.signs) = true) : IsSolution x (.points (trimPoints (x, points))) := by
  have subset := trimPoints_subset x points
  have spread' : covers x.axes ((trimPoints (x, points)).map x.signs) = true := by
    apply (covers_iff x _).mpr
    intro i hi
    obtain ⟨positive, negative⟩ := (covers_iff x points).mp spread i hi
    have keep (b : Bool) (available : ∃ p ∈ points, (x.signs p)[i]?.getD false = b) :
        ∃ p ∈ trimPoints (x, points), (x.signs p)[i]?.getD false = b := by
      obtain ⟨p, chosen⟩ := pointWithSign_exists x points i b available
      have inBoth : b ∈ [true, false] := by cases b <;> simp
      refine ⟨p, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_filterMap.mpr ⟨b, inBoth, chosen⟩⟩, (pointWithSign_spec x points i b chosen).2⟩
    exact ⟨keep true positive, keep false negative⟩
  simp only [IsSolution, check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨valid, trimPoints_length x points⟩, fun p h => inside p (subset h)⟩,
    fun p hp q hq => cell p (subset hp) q (subset hq)⟩, spread'⟩

theorem exists_bounded_witness (x : Instance) (ps : List Point)
    (valid : x.valid = true) (inside : ∀ p ∈ ps, x.validPoint p = true)
    (cell : ∀ p ∈ ps, ∀ q ∈ ps, close p q = true)
    (spread : covers x.axes (ps.map x.signs) = true) :
    ∃ witness : List Point, (∀ p ∈ witness, p ∈ ps) ∧ IsSolution x (.points witness) :=
  ⟨trimPoints (x, ps), fun _ h => trimPoints_subset x ps h, trimPoints_correct x ps valid inside cell spread⟩

ptime_compile trimPoints

end TFNP.StrongSperner
