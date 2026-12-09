import TFNP.Problems.LinearFixpoint.Weights

/-!
# Shared denominators for linear circuit traces

Choose a common denominator for input coordinates and multiply it by
the product of literal denominators. The checked linear gate order
bounds the power of that base needed at each evaluated wire.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt

def literalDenominators (c : Circuit) : List Nat :=
  (c.gates.filterMap Gate.constantValue).map Rational.denominator

def literalDenominatorProduct (c : Circuit) : Nat := (literalDenominators c).prod

theorem literalDenominator_dvd (c : Circuit) (q : Rational) (literal : Gate.constant q ∈ c.gates) :
    q.denominator ∣ literalDenominatorProduct c := by
  apply List.dvd_prod
  exact List.mem_map.mpr ⟨q, List.mem_filterMap.mpr ⟨.constant q,literal,rfl⟩, rfl⟩

theorem natList_prod_le_pow (xs : List Nat) (B : Nat) (bound : ∀ x ∈ xs, x ≤ B) :
    xs.prod ≤ B^xs.length := by
  induction xs with
  | nil => simp
  | cons n rest ih =>
    have head := bound n (List.mem_cons_self ..)
    have tail := ih (fun a h => bound a (List.mem_cons_of_mem _ h))
    rw [List.prod_cons, List.length_cons, pow_succ, mul_comm]
    exact Nat.mul_le_mul tail head

theorem literalDenominatorProduct_pos (c : Circuit) (valid : c.valid = true) :
    0 < literalDenominatorProduct c := by
  simp only [Circuit.valid, Bool.and_eq_true] at valid
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro d present
  obtain ⟨v, hMem, rfl⟩ := List.mem_map.mp present
  obtain ⟨gate, hGate, result⟩ := List.mem_filterMap.mp hMem
  have inCircuit : Gate.constant v ∈ c.gates := by
    cases gate <;> simp_all [Gate.constantValue]
  obtain ⟨j,hj,hValue⟩ := List.mem_iff_getElem.mp inCircuit
  have ready := validGates_ready_at c.inputs.length 0 c.gates valid.1 hj
  rw [hValue] at ready
  exact ((Rational.valid_iff _).mp ready).1

theorem literalDenominatorProduct_le (c : Circuit) :
    literalDenominatorProduct c ≤ 2^(c.measure*c.gates.length) := by
  have lengthBound : (literalDenominators c).length ≤ c.gates.length := by
    simp only [literalDenominators, List.length_map]
    exact List.length_filterMap_le _ _
  rw [pow_mul]
  exact (natList_prod_le_pow _ _ (fun d present => by
    obtain ⟨q,inLiterals,rfl⟩ := List.mem_map.mp present
    obtain ⟨g,inGates,selected⟩ := List.mem_filterMap.mp inLiterals
    have literal : Gate.constant q ∈ c.gates := by
      cases g <;> simp_all [Gate.constantValue]
    exact (fieldBounds q c.measure (c.literal_length_le q literal)).2)).trans
    (Nat.pow_le_pow_right (Nat.two_pow_pos _) lengthBound)

theorem Circuit.linearTrace_precision (c : Circuit) (valid : c.valid = true)
    (linear : LinearBlock 0 c.gates) (point : List Rational) (width : point.length = c.inputs.length)
    (unit : point.all inUnit = true) (commonDen : Nat)
    (divides : ∀ q ∈ point, q.denominator ∣ commonDen)
    (i : Nat) (hi : i < c.gates.length) :
    FitsPrecision (commonDen * literalDenominatorProduct c) (c.measure+c.gates.length) c.gates.length
      (read (c.evaluate point) i).toRat := by
  let base := commonDen * literalDenominatorProduct c
  have facts := valid
  simp only [Circuit.valid, Bool.and_eq_true] at facts
  have syntaxOK : validGates point.length ([] : List Rational).length c.gates = true := by
    simpa only [width, List.length_nil] using facts.1
  have pointDen (q : Rational) (h : q ∈ point) : 0 < q.denominator :=
    ((Rational.valid_iff _).mp ((inUnit_iff _).mp (List.all_eq_true.mp unit q h)).1).1
  have zero : FitsPrecision base c.measure 1 0 := by simp [FitsPrecision]
  have inputFits (j : Nat) : FitsPrecision base c.measure 1 (read point j).toRat := by
    cases readEq : point[j]? with
    | none => simpa only [RationalCircuit.read, readEq, Option.getD_none, Rational.toRat_zero] using zero
    | some q =>
      have member := List.mem_of_getElem? readEq
      obtain ⟨canonical, nonnegative, upper⟩ :=
        (inUnit_iff _).mp (List.all_eq_true.mp unit q member)
      simp only [RationalCircuit.read, readEq, Option.getD_some, FitsPrecision, mul_one, pow_one]
      rw [(Rational.fields_of_valid q canonical).2, abs_of_nonneg nonnegative]
      exact ⟨by decide, dvd_mul_of_dvd_left (divides q member) _, upper.trans (one_le_pow₀ (by decide))⟩
  have constFits (q : Rational) (member : Gate.constant q ∈ c.gates) : FitsPrecision base c.measure 1 q.toRat := by
    obtain ⟨j, inside, atIndex⟩ := List.mem_iff_getElem.mp member
    have ready := validGates_ready_at c.inputs.length 0 c.gates facts.1 inside
    rw [atIndex] at ready
    have canonical : q.valid = true := ready
    have positive := ((Rational.valid_iff _).mp canonical).1
    have denOne : (1 : Rat) ≤ q.denominator := by exact_mod_cast positive
    have numBound := (fieldBounds q c.measure (c.literal_length_le q member)).1
    have absolute : |q.toRat| ≤ (2 : Rat)^c.measure := by
      rw [Rational.toRat_eq_div, abs_div, abs_of_nonneg (Nat.cast_nonneg q.denominator : 0 ≤ (q.denominator : Rat)), ← Int.cast_abs, ← Nat.cast_natAbs]
      have num : (q.numerator.natAbs : Rat) ≤ (2 : Rat)^c.measure := by exact_mod_cast numBound
      have denPos : (0 : Rat) < q.denominator := by exact_mod_cast positive
      exact (div_le_iff₀ denPos).mpr (num.trans (le_mul_of_one_le_right (by positivity) denOne))
    simp only [FitsPrecision, mul_one, pow_one, (Rational.fields_of_valid q canonical).2]
    exact ⟨by decide, dvd_mul_of_dvd_right (literalDenominator_dvd c q member) _, absolute⟩
  have noBefore (j : Nat) : FitsPrecision base c.measure (readWeight [] j) (read [] j).toRat := by
    simpa only [readWeight, RationalCircuit.read, List.getElem?_nil, Option.getD_none, Rational.toRat_zero] using zero
  have evaluated := evaluateGates_precision base c.measure point [] [] c.gates pointDen
    (by simp) inputFits noBefore rfl constFits syntaxOK i hi
  have weight := linearWeight_le c valid (linearGates_of_block _ linear) i hi
  exact evaluated.mono le_rfl (weight.trans (Nat.succ_le_of_lt hi))

end TFNP.LinearFixpoint
