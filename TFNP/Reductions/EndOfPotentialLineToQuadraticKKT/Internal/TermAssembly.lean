import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.GateTerms
import TFNP.Problems.QuadraticKKT.Objective
import TFNP.Data.Circuit.RationalTrace.Precision

/-! # Assemble weighted sparse gate penalties into a quadratic instance -/

namespace TFNP.QuadraticKKT.Backpropagation

def QuadraticTerms.scale (weight : Rational) (q : QuadraticTerms) : QuadraticTerms :=
  ⟨q.linear.map fun t => (t.1, weight.mulRaw t.2),
    q.quadratic.map fun t => {t with coefficient := weight.mulRaw t.coefficient}⟩

def QuadraticTerms.combine (qs : List QuadraticTerms) : QuadraticTerms :=
  ⟨qs.flatMap QuadraticTerms.linear, qs.flatMap QuadraticTerms.quadratic⟩

theorem QuadraticTerms.scale_value (q : QuadraticTerms) (w : Rational) (x : Nat → Rat) :
    (q.scale w).value x = w.toRat*q.value x := by
  simp only [scale, value, List.map_map, Function.comp_def, Rational.mulRaw_toRat, mul_assoc,
    List.sum_map_mul_left, mul_add]

theorem QuadraticTerms.combine_value (qs : List QuadraticTerms) (x : Nat → Rat) :
    (QuadraticTerms.combine qs).value x = (qs.map fun q => q.value x).sum := by
  induction qs with
  | nil => simp [combine,value]
  | cons q qs ih =>
    simp only [combine, value, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    linarith only [ih]

private def linearDenominator (terms : List (Nat × Rational)) : Nat :=
  RationalCircuit.denominatorProduct (terms.map Prod.snd)

private def numeratorAt (common i : Nat) : List (Nat × Rational) → Int
  | [] => 0
  | (j,a) :: rest =>
    let tail := numeratorAt common i rest
    if j == i then a.numerator * ((common / a.denominator : Nat) : Int) + tail else tail

private def linearAt (common : Nat) (terms : List (Nat × Rational)) (i : Nat) : Rational :=
  (⟨numeratorAt common i terms, common⟩ : Rational).normalize

private theorem linearDenominator_dvd (terms : List (Nat × Rational)) {t : Nat × Rational}
    (h : t ∈ terms) : t.2.denominator ∣ linearDenominator terms := by
  induction terms with
  | nil => simp at h
  | cons head rest ih =>
    change t.2.denominator ∣ head.2.denominator * linearDenominator rest
    rcases List.mem_cons.mp h with rfl | tail
    · exact dvd_mul_right _ _
    · exact (ih tail).trans (dvd_mul_left ..)

private theorem numeratorAt_value (common i : Nat) (terms : List (Nat × Rational))
    (valid : ∀ t ∈ terms, 0 < t.2.denominator)
    (divides : ∀ t ∈ terms, t.2.denominator ∣ common) :
    (numeratorAt common i terms : Rat) = (common : Rat) *
      (terms.map fun t => if t.1 = i then t.2.toRat else 0).sum := by
  induction terms with
  | nil => simp [numeratorAt]
  | cons t terms ih =>
    rcases t with ⟨j,a⟩
    have tail := ih (fun t h => valid t (List.mem_cons_of_mem _ h))
      (fun t h => divides t (List.mem_cons_of_mem _ h))
    by_cases same : j = i
    · have den : (a.denominator : Rat) ≠ 0 := by
        exact_mod_cast (valid (j,a) List.mem_cons_self).ne'
      have factor : ((common / a.denominator : Nat) : Rat) * a.denominator = (common : Rat) := by
        exact_mod_cast Nat.div_mul_cancel (divides (j,a) List.mem_cons_self)
      have head :
          ((a.numerator * ((common / a.denominator : Nat) : Int) : Int) : Rat) =
            (common : Rat)*a.toRat := by
        rw [Rational.toRat_eq_div, ← mul_div_assoc]
        apply (eq_div_iff den).mpr
        rw [Int.cast_mul, Int.cast_natCast, mul_assoc, factor, mul_comm]
      simp only [numeratorAt, beq_iff_eq, same, ↓reduceIte, Int.cast_add, List.map_cons,
        List.sum_cons, head, tail, mul_add]
    · simpa only [numeratorAt, beq_iff_eq, same, ↓reduceIte, List.map_cons, List.sum_cons,
        zero_add] using tail

private theorem linearAt_value (terms : List (Nat × Rational)) (i : Nat)
    (positive : ∀ t ∈ terms, 0 < t.2.denominator) :
    (linearAt (linearDenominator terms) terms i).toRat =
      (terms.map fun t => if t.1 = i then t.2.toRat else 0).sum := by
  let common := linearDenominator terms
  have cPos : 0 < common := by
    unfold common linearDenominator RationalCircuit.denominatorProduct
    rw [List.map_map]
    change 0 < (terms.map (fun t => t.2.denominator)).prod
    apply List.prod_pos
    intro d h
    obtain ⟨t, member, rfl⟩ := List.mem_map.mp h
    exact positive t member
  unfold linearAt
  rw [Rational.normalize_toRat, Rational.toRat_eq_div]
  change (numeratorAt common i terms : Rat) / common = _
  rw [numeratorAt_value _ _ _ positive (fun _ h => linearDenominator_dvd terms h)]
  have den : (common : Rat) ≠ 0 := by exact_mod_cast cPos.ne'
  rw [show linearDenominator terms = common from rfl]
  field_simp

def QuadraticTerms.materialize (n : Nat) (q : QuadraticTerms) : Instance :=
  let common := linearDenominator q.linear
  ⟨(List.range n).map (linearAt common q.linear), q.canonicalize.quadratic⟩

theorem QuadraticTerms.materialize_width (n : Nat) (q : QuadraticTerms) :
    (q.materialize n).linear.length = n := by simp [materialize]

theorem QuadraticTerms.materialize_valid (n : Nat) (q : QuadraticTerms)
    (bounded : ∀ t ∈ q.quadratic, t.left < n ∧ t.right < n) :
    (q.materialize n).valid = true := by
  simp only [Instance.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, materialize_width]
  constructor
  · intro a h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact Rational.normalize_valid _
  · intro t h
    obtain ⟨t, member, rfl⟩ := List.mem_map.mp h
    exact ⟨bounded t member, Rational.normalize_valid _⟩

private theorem linear_on_range (coeff : Nat → Rational) (x : Nat → Rat) (start n : Nat) :
    linearObjective ((List.range' start n).map coeff) (fun j => x (start+j)) =
      ((List.range' start n).map fun i => (coeff i).toRat*x i).sum := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have shifted : (fun j => x (start+(j+1))) = fun j => x ((start+1)+j) := by
      funext j
      congr 1
      omega
    simp only [List.range'_succ, List.map_cons, linearObjective, Nat.add_zero, List.sum_cons]
    rw [shifted, ih]

private theorem indicator_sum {n i : Nat} (inside : i < n) (a : Rat) (x : Nat → Rat) :
    ((List.range n).map fun j => (if i = j then a else 0)*x j).sum = a*x i := by
  rw [← List.sum_toFinset _ (List.nodup_range)]
  have hf : (List.range n).toFinset = Finset.range n := by
    ext j
    simp
  rw [hf]
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ different
    simp [Ne.symm different]
  · exact fun absent => (absent (Finset.mem_range.mpr inside)).elim

private theorem linear_collect (n : Nat) (ts : List (Nat × Rational)) (x : Nat → Rat)
    (bound : ∀ t ∈ ts, t.1 < n) :
    ((List.range n).map fun i =>
      (ts.map fun t => if t.1 = i then t.2.toRat else 0).sum*x i).sum =
        (ts.map fun t => t.2.toRat*x t.1).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    rw [List.sum_map_add, indicator_sum (bound t List.mem_cons_self),
      ih (fun t h => bound t (List.mem_cons_of_mem _ h))]

theorem QuadraticTerms.materialize_value (n : Nat) (q : QuadraticTerms) (x : Nat → Rat)
    (bounded : ∀ t ∈ q.linear, t.1 < n) (positive : ∀ t ∈ q.linear, 0 < t.2.denominator) :
    (q.materialize n).objective x = q.value x := by
  have linear :
      linearObjective ((q.materialize n).linear) x = (q.linear.map fun t => t.2.toRat*x t.1).sum := by
    change linearObjective ((List.range n).map (linearAt (linearDenominator q.linear) q.linear)) x = _
    have sumEq := linear_on_range (linearAt (linearDenominator q.linear) q.linear) x 0 n
    simp only [Nat.zero_add, ← List.range_eq_range'] at sumEq
    rw [sumEq, List.map_congr_left (fun i _ => congrArg (· * x i)
      (linearAt_value q.linear i positive))]
    exact linear_collect _ _ _ bounded
  unfold Instance.objective
  rw [linear]
  simp only [materialize, canonicalize, value, List.map_map, Function.comp_def, Rational.normalize_toRat]

end TFNP.QuadraticKKT.Backpropagation
