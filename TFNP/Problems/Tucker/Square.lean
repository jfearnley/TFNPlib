import TFNP.Problems.Tucker

/-! # Two-bit labels on a two-dimensional Tucker grid -/

namespace TFNP.Tucker

theorem square_width (x : Instance) (h : x.valid .square = true) :
    x.bounds.length = 2 ∧ x.labeling.outputWidth = 2 := by
  simp [Instance.valid, Variant.usesSquare, Bool.and_eq_true] at h
  omega

private theorem two_bits (word : Bits) (width : word.length = 2) : ∃ a b : Bool, word = [a, b] := by
  cases word with
  | nil => simp at width
  | cons a tail =>
    cases tail with
    | nil => simp at width
    | cons b rest =>
      have empty : rest.length = 0 := by simp only [List.length_cons] at width; omega
      obtain rfl := List.length_eq_zero_iff.mp empty
      exact ⟨a, b, rfl⟩

theorem opposite_square (x : Instance) (valid : x.valid .square = true) (p q : Bits) :
    oppositeLabels x .square p q = oppositeLabels x .strongSquare p q := by
  obtain ⟨dim, width⟩ := square_width x valid
  obtain ⟨a, b, h⟩ := two_bits (x.labeling.eval p) ((x.labeling.eval_length p).trans width)
  obtain ⟨c, d, k⟩ := two_bits (x.labeling.eval q) ((x.labeling.eval_length q).trans width)
  simp only [oppositeLabels, Variant.usesSigns, Bool.false_eq_true, ↓reduceIte, h, k, labelIndex, dim]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem cluster_opposite (x : Instance) (valid : x.valid .square = true) (p q : Bits)
    (h : coversSigns x [p, q] = true) : oppositeLabels x .square p q = true := by
  obtain ⟨dim, width⟩ := square_width x valid
  obtain ⟨a, b, left⟩ := two_bits (x.labeling.eval p) ((x.labeling.eval_length p).trans width)
  obtain ⟨c, d, right⟩ := two_bits (x.labeling.eval q) ((x.labeling.eval_length q).trans width)
  rw [opposite_square x valid]
  simp only [coversSigns, List.map_cons, List.map_nil, left, right, dim] at h
  simp only [oppositeLabels, Variant.usesSigns, ↓reduceIte, left, right]
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [List.range_succ]

theorem opposite_cluster (x : Instance) (valid : x.valid .square = true) (p q : Bits)
    (h : oppositeLabels x .square p q = true) : coversSigns x [p, q] = true := by
  obtain ⟨dim, width⟩ := square_width x valid
  obtain ⟨a, b, left⟩ := two_bits (x.labeling.eval p) ((x.labeling.eval_length p).trans width)
  obtain ⟨c, d, right⟩ := two_bits (x.labeling.eval q) ((x.labeling.eval_length q).trans width)
  rw [opposite_square x valid] at h
  simp only [oppositeLabels, Variant.usesSigns, ↓reduceIte, left, right] at h
  simp only [coversSigns, List.map_cons, List.map_nil, left, right, dim]
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [List.range_succ]

theorem near_refl (x : Instance) (p : Bits) : near x p p = true := by
  unfold near
  generalize coordinates x p = row
  induction row with
  | nil => rfl
  | cons a tail ih => simp [ih]

theorem near_symm {x : Instance} {p q : Bits} (nearby : near x p q = true) : near x q p = true := by
  unfold near at *
  generalize coordinates x p = a at *
  generalize coordinates x q = b at *
  induction a generalizing b with
  | nil => simp
  | cons head rest ih =>
    cases b with
    | nil => simp
    | cons first tail =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at nearby ⊢
      exact ⟨⟨nearby.1.2, nearby.1.1⟩, ih tail nearby.2⟩

end TFNP.Tucker
