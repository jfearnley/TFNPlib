import TFNP.Problems.QuadraticKKT

/-! # The verifier's coordinate inequalities and projected-gradient equation -/

namespace TFNP.QuadraticKKT

open RationalCircuit (read)

def Monomial.slope (t : Monomial) (x : Nat → Rat) (i : Nat) : Rat :=
  (if t.left = i then t.coefficient.toRat * x t.right else 0) +
    (if t.right = i then t.coefficient.toRat * x t.left else 0)

/-- The derivative of the objective with respect to coordinate `i`. -/
def Instance.gradient (g : Instance) (x : Nat → Rat) (i : Nat) : Rat :=
  (read g.linear i).toRat + (g.quadratic.map fun t => t.slope x i).sum

private theorem read_pos {xs : List Rational} (h : ∀ q ∈ xs, 0 < q.denominator)
    (i : Nat) : 0 < (read xs i).denominator := by
  cases slot : xs[i]? with
  | none => simp [RationalCircuit.read, slot, Rational.zero]
  | some q =>
    simpa only [RationalCircuit.read, slot, Option.getD_some] using h q (List.mem_of_getElem? slot)

private theorem Monomial.partial_value (t : Monomial) (p : List Rational) (i : Nat)
    (coefficient : 0 < t.coefficient.denominator)
    (coords : ∀ q ∈ p, 0 < q.denominator) :
    0 < (t.partial p i).denominator ∧ (t.partial p i).toRat = t.slope (fun j => (read p j).toRat) i := by
  have factor (j : Nat) (condition : Prop) [Decidable condition] :
      let value := if condition then t.coefficient.mulRaw (read p j) else Rational.zero
      0 < value.denominator ∧
        value.toRat = if condition then t.coefficient.toRat * (read p j).toRat else 0 := by
    by_cases h : condition
    · simp only [h, ite_true, Rational.mulRaw_toRat, and_true]
      exact Rational.mulRaw_pos coefficient (read_pos coords j)
    · simp [h, Rational.zero, Rational.toRat]
  have left := factor t.right (t.left = i)
  have right := factor t.left (t.right = i)
  simp only [Monomial.partial, Monomial.slope, beq_iff_eq]
  exact ⟨Rational.addRaw_pos left.1 right.1,
    (Rational.addRaw_toRat left.1 right.1).trans (congrArg₂ (· + ·) left.2 right.2)⟩

private theorem foldPartial_value (terms : List Monomial) (p : List Rational) (i : Nat)
    (acc : Rational) (accPos : 0 < acc.denominator)
    (coefficients : ∀ t ∈ terms, 0 < t.coefficient.denominator)
    (coords : ∀ q ∈ p, 0 < q.denominator) :
    let result := terms.foldl (fun a t => a.addRaw (t.partial p i)) acc
    0 < result.denominator ∧ result.toRat = acc.toRat +
      (terms.map fun t => t.slope (fun j => (read p j).toRat) i).sum := by
  induction terms generalizing acc with
  | nil => simpa using accPos
  | cons t tail ih =>
    have part := t.partial_value p i (coefficients _ List.mem_cons_self) coords
    have rest := ih (acc.addRaw (t.partial p i)) (Rational.addRaw_pos accPos part.1)
      (fun t ht => coefficients t (List.mem_cons_of_mem _ ht))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons] at rest ⊢
    refine ⟨rest.1, ?_⟩
    rw [rest.2, Rational.addRaw_toRat accPos part.1, part.2, add_assoc]

theorem Instance.partial_value {g : Instance} (good : g.valid = true)
    (p : List Rational) (coords : ∀ q ∈ p, 0 < q.denominator) (i : Nat) :
    0 < (g.partial p i).denominator ∧
      (g.partial p i).toRat = g.gradient (fun j => (read p j).toRat) i := by
  simp only [Instance.valid, Bool.and_eq_true, List.all_eq_true] at good
  have linear (q : Rational) (member : q ∈ g.linear) :=
    ((Rational.valid_iff q).mp (good.1 q member)).1
  have terms (t : Monomial) (member : t ∈ g.quadratic) : 0 < t.coefficient.denominator := by
    have term := good.2 t member
    exact ((Rational.valid_iff t.coefficient).mp term.2).1
  exact foldPartial_value g.quadratic p i _ (read_pos linear i) terms coords

/-- The first-order sign conditions for one coordinate of a minimizer. -/
def CoordinateKKT (x dx : Rat) : Prop :=
  (0 < x → dx ≤ 0) ∧ (x < 1 → 0 ≤ dx)

/-- The sign conditions are equivalent to a fixed point of projection after
a unit gradient step. -/
theorem coordinateKKT_iff_clamp {x dx : Rat} (lo : 0 ≤ x) (hi : x ≤ 1) :
    CoordinateKKT x dx ↔ max 0 (min 1 (x - dx)) = x := by
  rcases eq_or_lt_of_le lo with rfl | pos
  · simp only [CoordinateKKT, lt_irrefl, false_implies, true_and, zero_lt_one, true_implies, zero_sub]
    constructor
    · intro h
      have neg : -dx ≤ 0 := neg_nonpos.mpr h
      rw [min_eq_right (neg.trans zero_le_one), max_eq_left neg]
    · intro h
      by_contra! negative
      have positive : 0 < min 1 (-dx) := lt_min zero_lt_one (neg_pos.mpr negative)
      linarith [le_max_right (0 : Rat) (min 1 (-dx))]
  rcases eq_or_lt_of_le hi with rfl | interior
  · simp only [CoordinateKKT, zero_lt_one, true_implies, lt_irrefl, false_implies, and_true]
    constructor
    · intro h
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · intro h
      by_contra! positive
      have smaller : min 1 (1 - dx) < 1 := (min_le_right _ _).trans_lt (by linarith)
      exact (ne_of_lt (max_lt zero_lt_one smaller)) h
  · simp only [CoordinateKKT, pos, interior, true_implies]
    constructor
    · rintro ⟨nonpos, nonneg⟩
      rw [le_antisymm nonpos nonneg, sub_zero, min_eq_right hi, max_eq_right lo]
    · intro fixed
      have clipped : min 1 (x - dx) = x := by
        rcases le_or_gt (min 1 (x - dx)) 0 with h | h
        · rw [max_eq_left h] at fixed
          exact (pos.ne fixed).elim
        · rwa [max_eq_right h.le] at fixed
      rcases le_or_gt 1 (x - dx) with h | h
      · rw [min_eq_left h] at clipped
        exact (interior.ne clipped.symm).elim
      · rw [min_eq_right h.le] at clipped
        exact ⟨by linarith, by linarith⟩

private theorem checkCoordinate_iff {p derivative : Rational} (hp : 0 < p.denominator)
    (hd : 0 < derivative.denominator) :
    checkCoordinate p derivative = true ↔
      p.valid = true ∧ 0 ≤ p.toRat ∧ p.toRat ≤ 1 ∧ CoordinateKKT p.toRat derivative.toRat := by
  have zeroPos : 0 < Rational.zero.denominator := by decide
  have onePos : 0 < Rational.one.denominator := by decide
  simp only [checkCoordinate, Bool.and_eq_true, Bool.or_eq_true, CoordinateKKT,
    Rational.le_iff_of_pos zeroPos hp, Rational.le_iff_of_pos hp onePos,
    Rational.le_iff_of_pos hp zeroPos, Rational.le_iff_of_pos hd zeroPos,
    Rational.le_iff_of_pos onePos hp, Rational.le_iff_of_pos zeroPos hd,
    Rational.toRat_zero, Rational.toRat_one, ← not_lt]
  constructor
  · rintro ⟨⟨⟨⟨valid, lower⟩, upper⟩, left⟩, right⟩
    refine ⟨valid, lower, upper, ?_, ?_⟩
    · intro h
      exact left.resolve_left (not_not_intro h)
    · intro h
      exact right.resolve_left (not_not_intro h)
  · rintro ⟨valid, lower, upper, left, right⟩
    refine ⟨⟨⟨⟨valid, lower⟩, upper⟩, ?_⟩, ?_⟩
    · by_cases h : 0 < p.toRat
      · exact Or.inr (left h)
      · exact Or.inl h
    · by_cases h : p.toRat < 1
      · exact Or.inr (right h)
      · exact Or.inl h

/-- An accepted point satisfies the exact box KKT conditions. Conversely,
canonical rational KKT points within the answer budget are accepted. -/
theorem isSolution_point_iff (g : Instance) (p : List Rational) :
    IsSolution g (.point p) ↔
      g.valid = true ∧ p.length = g.linear.length ∧
        (∀ i < p.length,
          let q := read p i
          q.valid = true ∧ 0 ≤ q.toRat ∧ q.toRat ≤ 1 ∧
            CoordinateKKT q.toRat (g.gradient (fun j => (read p j).toRat) i)) ∧
        (Answer.point p).encodedLength ≤ g.cutoff := by
  simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨valid, width⟩, checks⟩, budget⟩
    have pointPos (i : Nat) (hi : i < p.length) : 0 < (read p i).denominator := by
      have h := checks i hi
      simp only [checkCoordinate, Bool.and_eq_true] at h
      exact ((Rational.valid_iff _).mp h.1.1.1.1).1
    have coords (q : Rational) (member : q ∈ p) : 0 < q.denominator := by
      obtain ⟨i, hi, equal⟩ := List.mem_iff_getElem.mp member
      simpa only [RationalCircuit.read, List.getElem?_eq_getElem hi, Option.getD_some, equal] using pointPos i hi
    refine ⟨valid, width, fun i hi => ?_, budget⟩
    have value := g.partial_value valid p coords i
    simpa only [value.2] using (checkCoordinate_iff (pointPos i hi) value.1).mp (checks i hi)
  · rintro ⟨valid, width, signs, budget⟩
    have pointPos (i : Nat) (hi : i < p.length) : 0 < (read p i).denominator :=
      ((Rational.valid_iff _).mp (signs i hi).1).1
    have coords (q : Rational) (member : q ∈ p) : 0 < q.denominator := by
      obtain ⟨i, hi, equal⟩ := List.mem_iff_getElem.mp member
      simpa only [RationalCircuit.read, List.getElem?_eq_getElem hi, Option.getD_some, equal] using pointPos i hi
    refine ⟨⟨⟨valid, width⟩, fun i hi => ?_⟩, budget⟩
    have value := g.partial_value valid p coords i
    apply (checkCoordinate_iff (pointPos i hi) value.1).mpr
    simpa only [value.2] using signs i hi

end TFNP.QuadraticKKT
