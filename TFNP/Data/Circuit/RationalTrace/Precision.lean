import TFNP.Data.Circuit.RationalTrace.Values
import TFNP.Data.RationalDenominator
import TFNP.Data.RationalSize

/-!
# Precision propagation for rational circuits

Take a common multiple of all input and constant denominators. The
denominator of an intermediate value divides a power of this common
denominator. Addition, subtraction, and comparisons use the larger of
the input weights. Multiplication adds their weights. The magnitude bound
tracks gate depth separately from the weight.
-/

namespace TFNP.RationalCircuit

def FitsPrecision (base level weight : Nat) (value : Rat) : Prop :=
  0 < weight ∧ value.den ∣ base ^ weight ∧ |value| ≤ (2 : Rat) ^ (level * weight)

private theorem raiseWeight (base : Nat) {a b : Nat} (h : a ≤ b) : base ^ a ∣ base ^ b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact dvd_mul_right _ _

private theorem powBound {a b : Nat} (h : a ≤ b) : (2 : Rat) ^ a ≤ (2 : Rat) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

theorem FitsPrecision.mono {base level level' weight weight' : Nat} {p : Rat}
    (fits : FitsPrecision base level weight p) (time : level ≤ level') (size : weight ≤ weight') :
    FitsPrecision base level' weight' p :=
  ⟨fits.1.trans_le size, fits.2.1.trans (raiseWeight base size),
    fits.2.2.trans (powBound (Nat.mul_le_mul time size))⟩

theorem FitsPrecision.add {base level a b : Nat} {p q : Rat}
    (left : FitsPrecision base level a p) (right : FitsPrecision base level b q) :
    FitsPrecision base (level + 1) (max a b) (p + q) := by
  let w := max a b
  have hp := left.mono (Nat.le_refl level) (Nat.le_max_left a b)
  have hq := right.mono (Nat.le_refl level) (Nat.le_max_right a b)
  have wpos : 0 < w := hp.1
  have den := (Rat.add_den_dvd_lcm p q).trans (Nat.lcm_dvd hp.2.1 hq.2.1)
  refine ⟨wpos, den, ?_⟩
  calc
    |p + q| ≤ |p| + |q| := abs_add_le p q
    _ ≤ (2 : Rat) ^ (level * w) + 2 ^ (level * w) := add_le_add hp.2.2 hq.2.2
    _ = (2 : Rat) ^ (level * w + 1) := by rw [pow_succ]; ring
    _ ≤ (2 : Rat) ^ ((level + 1) * w) := by
      apply powBound
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem FitsPrecision.negate {base level a : Nat} {p : Rat}
    (fits : FitsPrecision base level a p) : FitsPrecision base level a (-p) := by
  simpa only [FitsPrecision, Rat.neg_den, abs_neg] using fits

theorem FitsPrecision.sub {base level a b : Nat} {p q : Rat}
    (left : FitsPrecision base level a p) (right : FitsPrecision base level b q) :
    FitsPrecision base (level + 1) (max a b) (p - q) := by
  rw [sub_eq_add_neg]
  exact left.add right.negate

theorem FitsPrecision.mul {base level a b : Nat} {p q : Rat}
    (left : FitsPrecision base level a p) (right : FitsPrecision base level b q) :
    FitsPrecision base (level + 1) (a + b) (p * q) := by
  have den : p.den * q.den ∣ base ^ (a + b) := by
    rw [pow_add]
    exact Nat.mul_dvd_mul left.2.1 right.2.1
  refine ⟨left.1.trans_le (Nat.le_add_right _ _), (Rat.mul_den_dvd _ _).trans den, ?_⟩
  calc
    |p * q| = |p| * |q| := abs_mul _ _
    _ ≤ (2 : Rat) ^ (level * a) * 2 ^ (level * b) :=
      mul_le_mul left.2.2 right.2.2 (abs_nonneg q) (by positivity)
    _ = (2 : Rat) ^ (level * (a + b)) := by rw [Nat.mul_add, pow_add]
    _ ≤ (2 : Rat) ^ ((level + 1) * (a + b)) :=
      powBound (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem FitsPrecision.min {base level a b : Nat} {p q : Rat}
    (left : FitsPrecision base level a p) (right : FitsPrecision base level b q) :
    FitsPrecision base (level + 1) (max a b) (Min.min p q) := by
  rcases le_total p q with h | h
  · rw [min_eq_left h]
    exact left.mono (Nat.le_succ _) (Nat.le_max_left _ _)
  · rw [min_eq_right h]
    exact right.mono (Nat.le_succ _) (Nat.le_max_right _ _)

theorem FitsPrecision.max {base level a b : Nat} {p q : Rat}
    (left : FitsPrecision base level a p) (right : FitsPrecision base level b q) :
    FitsPrecision base (level + 1) (max a b) (Max.max p q) := by
  rcases le_total p q with h | h
  · rw [max_eq_right h]
    exact right.mono (Nat.le_succ _) (Nat.le_max_right _ _)
  · rw [max_eq_left h]
    exact left.mono (Nat.le_succ _) (Nat.le_max_left _ _)

def Gate.weight (earlier : Nat → Nat) : Gate → Nat
  | .input _ | .constant _ => 1
  | .add a b | .sub a b | .min a b | .max a b => Max.max (earlier a) (earlier b)
  | .mul a b => earlier a + earlier b

theorem Gate.eval_precision (base level : Nat) (ports earlier : Nat → Rat) (weights : Nat → Nat)
    (input : ∀ i, FitsPrecision base level 1 (ports i))
    (prev : ∀ i, FitsPrecision base level (weights i) (earlier i))
    (gate : Gate)
    (constant : ∀ q, gate = .constant q → FitsPrecision base level 1 q.toRat) :
    FitsPrecision base (level + 1) (gate.weight weights) (gate.eval ports earlier) := by
  cases gate with
  | input i => exact (input i).mono (Nat.le_succ _) (Nat.le_refl _)
  | constant q => exact (constant q rfl).mono (Nat.le_succ _) (Nat.le_refl _)
  | add a b => exact (prev a).add (prev b)
  | sub a b => exact (prev a).sub (prev b)
  | mul a b => exact (prev a).mul (prev b)
  | min a b => exact (prev a).min (prev b)
  | max a b => exact (prev a).max (prev b)

def readWeight (weights : List Nat) (i : Nat) : Nat := weights[i]?.getD 1

def evaluateWeights (before : List Nat) : List Gate → List Nat
  | [] => []
  | gate :: gs =>
    let width := gate.weight (readWeight before)
    width :: evaluateWeights (before ++ [width]) gs

private theorem zero_fits (base level : Nat) : FitsPrecision base level 1 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · change 1 ∣ base ^ 1
    exact one_dvd _
  · simpa only [abs_zero] using (show (0 : Rat) ≤ (2 : Rat) ^ (level * 1) by positivity)

private theorem extend_prefix (base level : Nat) (before : List Rational) (prior : List Nat)
    (same : before.length = prior.length)
    (fits : ∀ i, FitsPrecision base level (readWeight prior i) (read before i).toRat)
    (q : Rational) (bound : Nat)
    (fresh : FitsPrecision base (level + 1) bound q.toRat) (i : Nat) :
    FitsPrecision base (level + 1) (readWeight (prior ++ [bound]) i)
      (read (before ++ [q]) i).toRat := by
  by_cases priorIndex : i < before.length
  · have wIndex := priorIndex.trans_eq same
    simp only [readWeight, read, List.getElem?_append_left priorIndex, List.getElem?_append_left wIndex]
    exact (fits i).mono (Nat.le_succ _) (Nat.le_refl _)
  · by_cases last : i = before.length
    · subst i
      have r := List.getElem?_append_right (l₁ := before) (l₂ := [q]) (Nat.le_refl before.length)
      have w := List.getElem?_append_right (l₁ := prior) (l₂ := [bound]) (show prior.length ≤ before.length by omega)
      rw [Nat.sub_self] at r
      rw [show before.length - prior.length = 0 by omega] at w
      simp only [readWeight, read, r, w, List.getElem?_cons_zero, Option.getD_some]
      exact fresh
    · have above : (before ++ [q]).length ≤ i := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have above' : (prior ++ [bound]).length ≤ i := by simpa only [List.length_append, List.length_cons,
        List.length_nil, ← same] using above
      simp only [readWeight, read, List.getElem?_eq_none above, List.getElem?_eq_none above',
        Option.getD_none, Rational.toRat_zero]
      exact zero_fits base (level + 1)

theorem evaluateGates_precision (base level : Nat) (ports before : List Rational) (prior : List Nat)
    (gates : List Gate) (portPos : ∀ q ∈ ports, 0 < q.denominator)
    (beforePos : ∀ q ∈ before, 0 < q.denominator)
    (portFits : ∀ i, FitsPrecision base level 1 (read ports i).toRat)
    (beforeFits : ∀ i, FitsPrecision base level (readWeight prior i) (read before i).toRat)
    (priorWidth : before.length = prior.length)
    (constants : ∀ q, Gate.constant q ∈ gates → FitsPrecision base level 1 q.toRat)
    (syntaxValid : validGates ports.length before.length gates = true) :
    ∀ i < gates.length,
      FitsPrecision base (level + gates.length) (readWeight (evaluateWeights prior gates) i)
        (read (evaluateGates ports before gates) i).toRat := by
  induction gates generalizing level before prior with
  | nil => intro i h; simp at h
  | cons g gs ih =>
    simp only [validGates, Bool.and_eq_true] at syntaxValid
    let raw := g.step ports before
    let q := raw.normalize
    let weight := g.weight (readWeight prior)
    have e := (g.step_correct ports before portPos beforePos syntaxValid.1).2
    have magnitude := g.eval_precision base level (fun i => (read ports i).toRat)
      (fun i => (read before i).toRat) (readWeight prior) portFits beforeFits
      (fun r h => constants r (h.symm ▸ List.mem_cons_self ..))
    have fresh : FitsPrecision base (level + 1) weight q.toRat := by
      rw [show q.toRat = raw.toRat from Rational.normalize_toRat _]
      exact e.symm ▸ magnitude
    intro i hi
    cases i with
    | zero =>
      change FitsPrecision base (level + (g :: gs).length) weight q.toRat
      exact fresh.mono (by simp only [List.length_cons]; omega) (Nat.le_refl _)
    | succ i =>
      have qPos := ((Rational.valid_iff q).mp (Rational.normalize_valid _)).1
      have prefixPos (r : Rational) (h : r ∈ before ++ [q]) : 0 < r.denominator := by
        rcases List.mem_append.mp h with old | new
        · exact beforePos r old
        · exact (List.mem_singleton.mp new).symm ▸ qPos
      have valid : validGates ports.length (before ++ [q]).length gs = true := by
        simpa only [List.length_append, List.length_cons, List.length_nil] using syntaxValid.2
      have fits' := ih (level + 1) (before ++ [q]) (prior ++ [weight]) prefixPos
        (fun i => (portFits i).mono (Nat.le_succ _) (Nat.le_refl _))
        (extend_prefix base level before prior priorWidth beforeFits q weight fresh)
        (by simp [priorWidth])
        (fun r h => (constants r (List.mem_cons_of_mem _ h)).mono (Nat.le_succ _) (Nat.le_refl _))
        valid i (Nat.lt_of_succ_lt_succ hi)
      change FitsPrecision base (level + (g :: gs).length) (readWeight (evaluateWeights
        (prior ++ [weight]) gs) i) (read (evaluateGates ports (before ++ [q]) gs) i).toRat
      rw [show level + (g :: gs).length = level + 1 + gs.length by simp; omega]
      exact fits'

theorem bitCount_pow_bound (n bits : Nat) (h : n ≤ 2 ^ bits) :
    Rational.bitCount n ≤ bits + 1 := by
  induction bits generalizing n with
  | zero =>
    have small : n ≤ 1 := by simpa only [pow_zero] using h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl | rfl
    · simp [Rational.bitCount]
    · rw [Rational.bitCount, Rational.bitCount]
      decide
  | succ bits ih =>
    rw [Rational.bitCount]
    split
    · omega
    · have smaller : n / 2 ≤ 2 ^ bits := by
        rw [pow_succ] at h
        omega
      have width := ih (n / 2) smaller
      omega

theorem FitsPrecision.encodedLength {base level weight bits : Nat} {r : Rational}
    (basePositive : 0 < base) (baseBound : base ≤ 2 ^ bits)
    (valid : r.valid = true) (fits : FitsPrecision base level weight r.toRat) :
    r.encodedLength ≤ 8 + 2 * ((level + bits) * weight) + 2 * (bits * weight) := by
  obtain ⟨num, den⟩ := Rational.fields_of_valid r valid
  have dSmall : r.denominator ≤ base ^ weight := by
    rw [← den]
    exact Nat.le_of_dvd (Nat.pow_pos basePositive) fits.2.1
  have dBound : r.denominator ≤ 2 ^ (bits * weight) := by
    rw [pow_mul]
    exact dSmall.trans (Nat.pow_le_pow_left baseBound _)
  have denPositive : (0 : Rat) < (r.denominator : Rat) := by
    exact_mod_cast ((Rational.valid_iff r).mp valid).1
  have a : |r.toRat| = (r.numerator.natAbs : Rat) / r.denominator := by
    rw [Rational.toRat_eq_div, abs_div, abs_of_pos denPositive, Nat.cast_natAbs, Int.cast_abs]
  have id : (r.numerator.natAbs : Rat) = |r.toRat| * r.denominator := by
    rw [a, div_mul_cancel₀ _ denPositive.ne']
  have dCast : (r.denominator : Rat) ≤ (2 : Rat) ^ (bits * weight) := by
    exact_mod_cast dBound
  have nRat : (r.numerator.natAbs : Rat) ≤ (2 : Rat) ^ ((level + bits) * weight) := by
    rw [id, Nat.add_mul, pow_add]
    exact mul_le_mul fits.2.2 dCast denPositive.le (by positivity)
  have nBound : r.numerator.natAbs ≤ 2 ^ ((level + bits) * weight) := by exact_mod_cast nRat
  have nWidth := bitCount_pow_bound r.numerator.natAbs _ nBound
  have dWidth := bitCount_pow_bound r.denominator _ dBound
  unfold Rational.encodedLength
  omega

private theorem lt_pow_bitCount (n : Nat) : n < 2 ^ (Rational.bitCount n) := by
  rw [Rational.bitCount]
  split
  · omega
  · rw [pow_succ]
    have smaller := lt_pow_bitCount (n / 2)
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by decide)

theorem fieldBounds (q : Rational) (bits : Nat) (h : q.encodedLength ≤ bits) :
    q.numerator.natAbs ≤ 2 ^ bits ∧ q.denominator ≤ 2 ^ bits := by
  unfold Rational.encodedLength at h
  have n := (lt_pow_bitCount q.numerator.natAbs).le
  have d := (lt_pow_bitCount q.denominator).le
  exact ⟨n.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    d.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

def denominatorProduct (qs : List Rational) : Nat := (qs.map Rational.denominator).prod

theorem denominatorProduct_pos (qs : List Rational)
    (valid : ∀ q ∈ qs, q.valid = true) : 0 < denominatorProduct qs := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    exact Nat.mul_pos ((Rational.valid_iff q).mp (valid q (List.mem_cons_self ..))).1
      (ih (fun r hr => valid r (List.mem_cons_of_mem _ hr)))

private theorem denominatorProduct_dvd (qs : List Rational) {q : Rational} (h : q ∈ qs) :
    q.denominator ∣ denominatorProduct qs := by
  induction qs with
  | nil => simp at h
  | cons head rest ih =>
    change q.denominator ∣ head.denominator * denominatorProduct rest
    rcases List.mem_cons.mp h with rfl | old
    · exact dvd_mul_right _ _
    · exact (ih old).trans (dvd_mul_left _ _)

private theorem denominatorProduct_le (qs : List Rational) (bits : Nat)
    (sizes : ∀ q ∈ qs, q.encodedLength ≤ bits) : denominatorProduct qs ≤ 2 ^ (bits * qs.length) := by
  induction qs with
  | nil => simp [denominatorProduct]
  | cons q qs ih =>
    have hq := (fieldBounds q bits (sizes q (List.mem_cons_self ..))).2
    have tail := ih (fun r hr => sizes r (List.mem_cons_of_mem _ hr))
    change q.denominator * denominatorProduct qs ≤ 2 ^ (bits * (qs.length + 1))
    rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ (bits * qs.length))]
    exact Nat.mul_le_mul hq tail

def Gate.constantValue : Gate → Option Rational
  | .constant q => some q
  | _ => none

def Circuit.primitiveValues (c : Circuit) (ports : List Rational) : List Rational :=
  ports ++ c.gates.filterMap Gate.constantValue

private theorem input_fits (values : List Rational) (bits : Nat)
    (bounded : ∀ r ∈ values, r.encodedLength ≤ bits) (q : Rational) (member : q ∈ values)
    (valid : q.valid = true) : FitsPrecision (denominatorProduct values) bits 1 q.toRat := by
  obtain ⟨n, _⟩ := fieldBounds q bits (bounded q member)
  have nRat : (q.numerator.natAbs : Rat) ≤ (2 : Rat) ^ bits := by exact_mod_cast n
  have denom : (1 : Rat) ≤ (q.denominator : Rat) := by
    exact_mod_cast (Nat.succ_le_iff.mpr ((Rational.valid_iff q).mp valid).1)
  have positive : (0 : Rat) < (q.denominator : Rat) := by linarith
  have numer : (q.toRat).den = q.denominator := (Rational.fields_of_valid q valid).2
  refine ⟨by decide, ?_, ?_⟩
  · rw [numer, pow_one]
    exact denominatorProduct_dvd values member
  · rw [Rational.toRat_eq_div, abs_div, abs_of_pos positive, ← Int.cast_abs, ← Nat.cast_natAbs, Nat.mul_one]
    calc
      (q.numerator.natAbs : Rat) / q.denominator ≤ q.numerator.natAbs := by
        apply (div_le_iff₀ positive).mpr
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left denom (show (0 : Rat) ≤ (q.numerator.natAbs : Rat) by positivity)
      _ ≤ _ := nRat

theorem Circuit.arithmetic_precision (c : Circuit) (ports : List Rational) (bits weightLimit : Nat)
    (valid : c.valid = true) (inputWidth : c.inputs.length = ports.length)
    (allValid : ∀ q ∈ c.primitiveValues ports, q.valid = true)
    (primitiveSize : ∀ q ∈ c.primitiveValues ports, q.encodedLength ≤ bits)
    (weights : ∀ i < c.gates.length, readWeight (evaluateWeights [] c.gates) i ≤ weightLimit) :
    ∀ i < c.gates.length, FitsPrecision (denominatorProduct (c.primitiveValues ports))
      (bits + c.gates.length) weightLimit (read (c.evaluate ports) i).toRat := by
  let data := c.primitiveValues ports
  let base := denominatorProduct data
  have inputValid (q : Rational) (h : q ∈ ports) : q.valid = true :=
    allValid q (List.mem_append_left _ h)
  have portsFit (i : Nat) : FitsPrecision base bits 1 (read ports i).toRat := by
    cases h : ports[i]? with
    | none =>
      have z := zero_fits base bits
      change FitsPrecision base bits 1 (ports[i]?.getD Rational.zero).toRat
      rw [h]
      exact z
    | some q =>
      have member := List.mem_of_getElem? h
      have qFit := input_fits data bits primitiveSize q (List.mem_append_left _ member) (inputValid q member)
      simpa only [read, h, Option.getD_some] using qFit
  have nilFit (i : Nat) : FitsPrecision base bits (readWeight [] i) (read [] i).toRat := by
    simpa only [readWeight, read, List.getElem?_nil, Option.getD_none, Rational.toRat_zero] using zero_fits base bits
  have constantFit (q : Rational) (h : Gate.constant q ∈ c.gates) :
      FitsPrecision base bits 1 q.toRat := by
    have member : q ∈ data :=
      List.mem_append_right _ (List.mem_filterMap.mpr ⟨Gate.constant q, h, rfl⟩)
    exact input_fits data bits primitiveSize q member (allValid q member)
  have layout : validGates ports.length 0 c.gates = true := by
    simp only [Circuit.valid, Bool.and_eq_true] at valid
    exact inputWidth ▸ valid.1
  have portPos (q : Rational) (h : q ∈ ports) : 0 < q.denominator :=
    ((Rational.valid_iff q).mp (inputValid q h)).1
  intro i hi
  have fits := evaluateGates_precision base bits ports [] [] c.gates portPos (by simp) portsFit nilFit
    rfl constantFit layout i hi
  exact fits.mono (Nat.le_refl _) (weights i hi)

theorem Circuit.arithmetic_size (c : Circuit) (ports : List Rational) (bits weightLimit : Nat)
    (valid : c.valid = true) (inputWidth : c.inputs.length = ports.length)
    (allValid : ∀ q ∈ c.primitiveValues ports, q.valid = true)
    (primitiveSize : ∀ q ∈ c.primitiveValues ports, q.encodedLength ≤ bits)
    (weights : ∀ i < c.gates.length, readWeight (evaluateWeights [] c.gates) i ≤ weightLimit) :
    ∀ i < c.gates.length, (read (c.evaluate ports) i).encodedLength ≤
      8 + 2 * ((bits + c.gates.length + bits * (c.primitiveValues ports).length) * weightLimit) +
        2 * ((bits * (c.primitiveValues ports).length) * weightLimit) := by
  intro i hi
  have fits := c.arithmetic_precision ports bits weightLimit valid inputWidth allValid primitiveSize weights i hi
  exact fits.encodedLength (denominatorProduct_pos _ allValid)
    (denominatorProduct_le _ bits primitiveSize) (c.evaluated_read_valid ports i)

end TFNP.RationalCircuit
