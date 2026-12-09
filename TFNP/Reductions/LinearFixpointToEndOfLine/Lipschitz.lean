import TFNP.Data.Circuit.RationalTrace.Blocks
import TFNP.Data.Circuit.RationalTrace.Weight
import TFNP.Data.Circuit.RationalTrace.Values
import TFNP.Data.Circuit.RationalTrace.Measure
import TFNP.Problems.ContinuousLocalOpt.Model

/-! # An explicit modulus for piecewise-linear circuits

The gates for addition and subtraction amplify an error by at most two.
Literal multiplication amplifies it by at most the magnitude of the
literal, and minimum, maximum, and clamping preserve a common bound.
-/

namespace TFNP.RationalCircuit

private theorem max_difference_le (a b c d : Rat) : |max a b - max c d| ≤ max |a - c| |b - d| := by
  let bound := max |a - c| |b - d|
  obtain ⟨acLower, acUpper⟩ := abs_le.mp (le_max_left |a - c| |b - d|)
  obtain ⟨bdLower, bdUpper⟩ := abs_le.mp (le_max_right |a - c| |b - d|)
  have upper : max a b ≤ max c d + bound :=
    max_le (by linarith [le_max_left c d]) (by linarith [le_max_right c d])
  have lower : max c d ≤ max a b + bound :=
    max_le (by linarith [le_max_left a b]) (by linarith [le_max_right a b])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem min_difference_le (a b c d : Rat) : |min a b - min c d| ≤ max |a - c| |b - d| := by
  have negMin (x y : Rat) : max (-x) (-y) = -min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
  simpa only [negMin, neg_sub_neg, abs_sub_comm] using max_difference_le (-a) (-b) (-c) (-d)

private theorem abs_literal_le (q : Rational) (n : Nat) (h : q.encodedLength ≤ n) :
    |q.toRat| ≤ (2 : Rat)^n := by
  have num := (fieldBounds q n h).1
  have bound : (q.numerator.natAbs : Rat) ≤ (2 : Rat)^n := by exact_mod_cast num
  rw [Rational.toRat_eq_div, abs_div, abs_of_nonneg (by positivity : (0 : Rat) ≤ q.denominator)]
  by_cases zero : q.denominator = 0
  · rw [zero, Nat.cast_zero, div_zero]
    positivity
  · have den : (1 : Rat) ≤ q.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact (div_le_self (by positivity) den).trans bound

/-- A power of two bounds all literal magnitudes and is at least two. -/
def Circuit.lipschitzBase (c : Circuit) : Rat := 2 ^ (c.measure + 1)

theorem Circuit.two_le_lipschitzBase (c : Circuit) : 2 ≤ c.lipschitzBase := by
  unfold Circuit.lipschitzBase
  simpa only [pow_one] using pow_le_pow_right₀ (show (1 : Rat) ≤ 2 by decide) (show 1 ≤ c.measure + 1 by omega)

theorem Circuit.literal_le_lipschitzBase (c : Circuit) (q : Rational) (hq : Gate.constant q ∈ c.gates) :
    |q.toRat| ≤ c.lipschitzBase :=
  abs_literal_le q _ ((c.literal_length_le q hq).trans (Nat.le_succ _))

/-- A uniform input perturbation is amplified by at most one factor of
`lipschitzBase` per circuit gate. -/
theorem Circuit.evaluated_difference (c : Circuit) (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (u v a b : Nat → Rat) (left : Evaluated u a 0 c.gates) (right : Evaluated v b 0 c.gates)
    (δ : Rat) (nonnegative : 0 ≤ δ) (close : ∀ p < c.inputs.length, |u p - v p| ≤ δ) :
    ∀ i < c.gates.length, |a i - b i| ≤ c.lipschitzBase ^ (i + 1) * δ := by
  let B := c.lipschitzBase
  have one : 1 ≤ B := (by decide : (1 : Rat) ≤ 2).trans c.two_le_lipschitzBase
  have two : 2 ≤ B := c.two_le_lipschitzBase
  have ordering := valid
  simp only [Circuit.valid, Bool.and_eq_true] at ordering
  have constant (j : Nat) (lit : LiteralAt 0 c.gates j) :
      ∃ q : Rational, a j = q.toRat ∧ b j = q.toRat ∧ |q.toRat| ≤ B := by
    obtain ⟨q, _, stored⟩ := lit
    rw [Nat.sub_zero] at stored
    obtain ⟨inside, h⟩ := List.getElem?_eq_some_iff.mp stored
    have qa := left j inside
    have qb := right j inside
    rw [Nat.zero_add, h] at qa qb
    exact ⟨q, qa, qb, c.literal_le_lipschitzBase q (h ▸ List.getElem_mem inside)⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i prior =>
    intro inside
    let M := B^i * δ
    have m0 : 0 ≤ M := mul_nonneg (pow_nonneg (by linarith) _) nonnegative
    have product : B^(i+1) * δ = B * M := by change B^(i+1) * δ = B * (B^i * δ); rw [pow_succ]; ring
    change |a i - b i| ≤ B^(i+1) * δ
    rw [product]
    have grows : M ≤ B*M := le_mul_of_one_le_left m0 one
    have sumBound : M+M ≤ B*M := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right two m0
    have earlier (j : Nat) (h : j < i) : |a j - b j| ≤ M :=
      (prior j h (h.trans inside)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one h) nonnegative)
    have maxError (j k : Nat) (h : j < i ∧ k < i) : max |a j - b j| |a k - b k| ≤ B*M :=
      (max_le (earlier j h.1) (earlier k h.2)).trans grows
    have ready := validGates_ready_at c.inputs.length 0 c.gates ordering.1 inside
    have la := left i inside
    have rb := right i inside
    rw [Nat.zero_add] at ready la rb
    rw [la, rb]
    cases gate : c.gates[i] with
    | input p =>
      have hp : p < c.inputs.length := by simpa only [gate, Gate.ready, decide_eq_true_eq] using ready
      have d : δ ≤ M := le_mul_of_one_le_left nonnegative (one_le_pow₀ one)
      exact (close p hp).trans (d.trans grows)
    | constant q => simpa only [Gate.eval, sub_self, abs_zero] using mul_nonneg (by linarith : 0 ≤ B) m0
    | add j k =>
      have h : j < i ∧ k < i := by simpa only [gate, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
      simp only [Gate.eval]
      rw [show a j + a k - (b j + b k) = (a j - b j) + (a k - b k) by ring]
      exact (abs_add_le ..).trans ((add_le_add (earlier j h.1) (earlier k h.2)).trans sumBound)
    | sub j k =>
      have h : j < i ∧ k < i := by simpa only [gate, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
      simp only [Gate.eval]
      rw [show a j - a k - (b j - b k) = (a j - b j) - (a k - b k) by ring]
      exact (abs_sub _ _).trans ((add_le_add (earlier j h.1) (earlier k h.2)).trans sumBound)
    | mul j k =>
      have h : j < i ∧ k < i := by simpa only [gate, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
      simp only [Gate.eval]
      rcases linear j k (gate ▸ List.getElem_mem inside) with hj | hk
      · obtain ⟨q, aj, bj, size⟩ := constant j hj
        rw [aj, bj, ← mul_sub, abs_mul]
        exact mul_le_mul size (earlier k h.2) (abs_nonneg _) (by linarith)
      · obtain ⟨q, ak, bk, size⟩ := constant k hk
        rw [ak, bk, ← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul size (earlier j h.1) (abs_nonneg _) (by linarith)
    | min j k =>
      have h : j < i ∧ k < i := by simpa only [gate, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
      exact (min_difference_le ..).trans (maxError j k h)
    | max j k =>
      have h : j < i ∧ k < i := by simpa only [gate, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
      exact (max_difference_le ..).trans (maxError j k h)


/-- The input and output comparison uses a Lipschitz constant of this
binary precision. It can be represented with polynomially many bits. -/
def Circuit.lipschitzExponent (c : Circuit) : Nat := (c.measure + 1) * c.gates.length

theorem Circuit.clampedOutput_difference (c : Circuit) (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (u v : List Rational) (uw : u.length = c.inputs.length) (vw : v.length = c.inputs.length)
    (uv : u.all Rational.valid = true) (vv : v.all Rational.valid = true)
    (δ : Rat) (nonnegative : 0 ≤ δ) (close : ∀ i < c.inputs.length, |(read u i).toRat - (read v i).toRat| ≤ δ)
    (i : Nat) (inside : i < c.outputs.length) :
    |(ContinuousLocalOpt.onOutput c (c.evaluate u) i).toRat -
      (ContinuousLocalOpt.onOutput c (c.evaluate v) i).toRat| ≤ (2 : Rat)^c.lipschitzExponent * δ := by
  have shape := valid
  simp only [Circuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at shape
  let j := c.outputs[i]
  have wire : j < c.gates.length := shape.2 j (List.getElem_mem inside)
  let a := read (c.evaluate u) j
  let b := read (c.evaluate v) j
  have da := ((Rational.valid_iff _).mp (c.evaluated_read_valid u j)).1
  have db := ((Rational.valid_iff _).mp (c.evaluated_read_valid v j)).1
  have diff := c.evaluated_difference valid linear _ _ _ _ (c.evaluated u valid uw.symm uv)
    (c.evaluated v valid vw.symm vv) δ nonnegative close j wire
  change |a.toRat - b.toRat| ≤ c.lipschitzBase ^ (j + 1) * δ at diff
  have one : 1 ≤ c.lipschitzBase := (by decide : (1 : Rat) ≤ 2).trans c.two_le_lipschitzBase
  have total := diff.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one (Nat.succ_le_of_lt wire)) nonnegative)
  unfold Circuit.lipschitzBase at total
  rw [← pow_mul] at total
  simp only [ContinuousLocalOpt.onOutput, List.getElem?_eq_getElem inside, Option.getD_some]
  change |(ContinuousLocalOpt.clamp a).toRat - (ContinuousLocalOpt.clamp b).toRat| ≤ _
  rw [ContinuousLocalOpt.clamp_eq da, ContinuousLocalOpt.clamp_eq db]
  have outer := max_difference_le (0 : Rat) (min 1 a.toRat) 0 (min 1 b.toRat)
  have inner := min_difference_le (1 : Rat) a.toRat 1 b.toRat
  simp only [sub_self, abs_zero] at outer inner
  rw [max_eq_right (abs_nonneg (min 1 a.toRat - min 1 b.toRat))] at outer
  rw [max_eq_right (abs_nonneg (a.toRat - b.toRat))] at inner
  exact outer.trans (inner.trans total)


/-- A pair of opposite displacement signs for a coordinate bounds the
residual at any point within the same sampling radius of both witnesses. -/
theorem Circuit.clampedOutput_residual_le_of_slack_signs (c : Circuit) (valid : c.valid = true)
    (linear : LinearBlock 0 c.gates) (square : c.inputs.length = c.outputs.length)
    (point plus minus : List Rational)
    (pointWidth : point.length = c.inputs.length) (plusWidth : plus.length = c.inputs.length)
    (minusWidth : minus.length = c.inputs.length) (pointValid : point.all Rational.valid = true)
    (plusValid : plus.all Rational.valid = true) (minusValid : minus.all Rational.valid = true)
    (δ : Rat) (nonnegative : 0 ≤ δ)
    (plusClose : ∀ j < c.inputs.length, |(read point j).toRat - (read plus j).toRat| ≤ δ)
    (minusClose : ∀ j < c.inputs.length, |(read point j).toRat - (read minus j).toRat| ≤ δ)
    (slack : Rat) (slackNonnegative : 0 ≤ slack)
    (i : Nat) (inside : i < c.outputs.length)
    (plusSign : (read plus i).toRat ≤ (ContinuousLocalOpt.onOutput c (c.evaluate plus) i).toRat)
    (minusSign : (ContinuousLocalOpt.onOutput c (c.evaluate minus) i).toRat ≤ (read minus i).toRat + slack) :
    |(ContinuousLocalOpt.onOutput c (c.evaluate point) i).toRat - (read point i).toRat| ≤
      ((2 : Rat)^c.lipschitzExponent + 1) * δ + slack := by
  have atInput : i < c.inputs.length := square.symm ▸ inside
  have p₁ := (abs_le.mp (plusClose i atInput)).2
  have p₂ := (abs_le.mp (minusClose i atInput)).1
  have f₁ := (abs_le.mp (c.clampedOutput_difference valid linear point plus pointWidth plusWidth pointValid
    plusValid δ nonnegative plusClose i inside)).1
  have f₂ := (abs_le.mp (c.clampedOutput_difference valid linear point minus pointWidth minusWidth pointValid
    minusValid δ nonnegative minusClose i inside)).2
  rw [abs_le, add_mul, one_mul]
  constructor <;> linarith

theorem Circuit.clampedOutput_residual_le_of_signs (c : Circuit) (valid : c.valid = true)
    (linear : LinearBlock 0 c.gates) (square : c.inputs.length = c.outputs.length)
    (point plus minus : List Rational)
    (pointWidth : point.length = c.inputs.length) (plusWidth : plus.length = c.inputs.length)
    (minusWidth : minus.length = c.inputs.length) (pointValid : point.all Rational.valid = true)
    (plusValid : plus.all Rational.valid = true) (minusValid : minus.all Rational.valid = true)
    (δ : Rat) (nonnegative : 0 ≤ δ)
    (plusClose : ∀ j < c.inputs.length, |(read point j).toRat - (read plus j).toRat| ≤ δ)
    (minusClose : ∀ j < c.inputs.length, |(read point j).toRat - (read minus j).toRat| ≤ δ)
    (i : Nat) (inside : i < c.outputs.length)
    (plusSign : (read plus i).toRat ≤ (ContinuousLocalOpt.onOutput c (c.evaluate plus) i).toRat)
    (minusSign : (ContinuousLocalOpt.onOutput c (c.evaluate minus) i).toRat ≤ (read minus i).toRat) :
    |(ContinuousLocalOpt.onOutput c (c.evaluate point) i).toRat - (read point i).toRat| ≤
      ((2 : Rat)^c.lipschitzExponent + 1) * δ := by
  have bound := c.clampedOutput_residual_le_of_slack_signs valid linear square point plus minus
    pointWidth plusWidth minusWidth pointValid plusValid minusValid δ nonnegative plusClose minusClose
    0 (le_refl _) i inside plusSign (by simpa only [add_zero] using minusSign)
  simpa only [add_zero] using bound

end TFNP.RationalCircuit
