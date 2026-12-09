import TFNP.Problems.Brouwer.Semantics
import TFNP.Problems.ContinuousLocalOpt.EvaluationSize
import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantWidth

/-! # A uniform bound on the size of mesh witnesses -/

namespace TFNP.Brouwer

open RationalCircuit ContinuousLocalOpt LinearSystem

private theorem magnitudeWidth_bits (n : Nat) : (magnitudeWidth n).length = Rational.bitCount n := by
  rw [magnitudeWidth, Rational.bitCount]
  split
  · rfl
  · rw [List.length_cons, magnitudeWidth_bits (n/2)]
termination_by n

private theorem meshBits_le (x : Instance) : (magnitudeWidth x.mesh).length ≤ x.measure := by
  rw [magnitudeWidth_bits]
  change _ ≤ 1 + x.circuit.inputs.length + x.circuit.measure + (2 * Rational.bitCount x.mesh + 1) +
    x.epsilon.encodedLength + (2 * Rational.bitCount x.lipschitz + 1)
  omega

private theorem sampleCoordinate_size (x : Instance) (meshPositive : 0 < x.mesh) (q : Rational)
    (unit : inUnit q = true) (grid : q.denominator ∣ x.mesh) : q.encodedLength ≤ 12*x.measure := by
  obtain ⟨valid, lower, upper⟩ := (inUnit_iff q).mp unit
  have pos := ((Rational.valid_iff q).mp valid).1
  have numNonnegative : 0 ≤ q.numerator := by
    rw [← (Rational.fields_of_valid q valid).1]
    exact Rat.num_nonneg.mpr lower
  rw [Rational.toRat_eq_div] at upper
  have dPos : (0 : Rat) < q.denominator := by exact_mod_cast pos
  have numeratorBound : (q.numerator : Rat) ≤ q.denominator := by
    simpa only [one_mul] using (div_le_iff₀ dPos).mp upper
  have natBound : q.numerator.natAbs ≤ q.denominator := by
    rw [← Int.ofNat_le, Int.natAbs_of_nonneg numNonnegative]
    exact_mod_cast numeratorBound
  have den := Nat.le_of_dvd meshPositive grid
  have meshBound : x.mesh ≤ 2^x.measure := (magnitudeWidth_spec _).le.trans
    (Nat.pow_le_pow_right (by decide) (meshBits_le x))
  have numSize := bitCount_pow_bound q.numerator.natAbs x.measure (natBound.trans (den.trans meshBound))
  have denSize := bitCount_pow_bound q.denominator x.measure (den.trans meshBound)
  have positive : 1 ≤ x.measure := by unfold Instance.measure; omega
  unfold Rational.encodedLength
  omega

theorem checkedSample_size (x : Instance) (valid : x.valid = true) (sample : Sample)
    (checked : sample.check x = true) : sample.encodedLength ≤ 500*x.measure^5 := by
  let n := x.measure
  let c := x.circuit
  have h := valid
  simp only [Instance.valid, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
  have meshPositive : 0 < x.mesh := h.1.1.1.2
  have checkedWeights : c.checkWeights x.weights = true := h.1.1.1.1.1
  obtain ⟨width, cube, divides, exactTrace⟩ := sample.checked checked
  have cValid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checkedWeights).1).1
  have ready := (Bool.and_eq_true_iff.mp cValid).1
  have positive : 1 ≤ n := by unfold n Instance.measure; omega
  have dimensions : c.inputs.length + c.measure ≤ n := by
    change x.circuit.inputs.length + x.circuit.measure ≤ x.measure
    unfold Instance.measure
    omega
  have gateCount : c.gates.length ≤ n := c.gates_length_le.trans (by omega)
  have pointSize (q : Rational) (member : q ∈ sample.point) : q.encodedLength ≤ 12*n :=
    sampleCoordinate_size x meshPositive q (List.all_eq_true.mp cube q member) (divides q member)
  have literal (q : Rational) (h : q ∈ c.gates.filterMap Gate.constantValue) : Gate.constant q ∈ c.gates := by
    obtain ⟨g, member, selected⟩ := List.mem_filterMap.mp h
    cases g <;> simp_all [Gate.constantValue]
  have primitiveValid (q : Rational) (member : q ∈ c.primitiveValues sample.point) : q.valid = true := by
    rcases List.mem_append.mp member with point | constant
    · exact ((inUnit_iff q).mp (List.all_eq_true.mp cube q point)).1
    · obtain ⟨i, inside, equation⟩ := List.mem_iff_getElem.mp (literal q constant)
      have gate := validGates_ready_at c.inputs.length 0 c.gates ready inside
      rw [equation] at gate
      exact gate
  have primitiveSize (q : Rational) (member : q ∈ c.primitiveValues sample.point) : q.encodedLength ≤ 12*n := by
    rcases List.mem_append.mp member with point | constant
    · exact pointSize q point
    · exact (c.literal_length_le q (literal q constant)).trans (by omega)
  have primitiveCount : (c.primitiveValues sample.point).length ≤ n := by
    have literals := List.length_filterMap_le Gate.constantValue c.gates
    simp only [Circuit.primitiveValues, List.length_append, show sample.point.length = c.inputs.length from width]
    have gates := c.gates_length_le
    omega
  have weightLimit : c.weightLimit ≤ 4*n^2 := by
    have b : c.gates.length+1 ≤ 2*n := by omega
    change (c.gates.length+1)*(c.gates.length+1) ≤ _
    exact (Nat.mul_le_mul b b).trans_eq (by ring)
  have n2 : n ≤ n^2 := by
    rw [pow_two]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n positive
  have mass := Nat.mul_le_mul_left (12*n) primitiveCount
  rw [show 12*n*n = 12*(n^2) by ring] at mass
  have base : 12*n + c.gates.length + 12*n*(c.primitiveValues sample.point).length ≤ 25*n^2 := by omega
  have traceSize (q : Rational) (member : q ∈ c.evaluate sample.point) : q.encodedLength ≤ 304*n^4 := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp member
    have inside : j < c.gates.length := by simpa only [Circuit.evaluate,evaluateGates_length] using hj
    have bound := c.arithmetic_size sample.point (12*n) c.weightLimit cValid width.symm primitiveValid primitiveSize
      (c.checkedWeights x.weights checkedWeights).2 j inside
    have entry : read (c.evaluate sample.point) j = q := by
      simp only [RationalCircuit.read,List.getElem?_eq_getElem hj,Option.getD_some,eq]
    rw [entry] at bound
    have first := Nat.mul_le_mul base weightLimit
    have second := Nat.mul_le_mul mass weightLimit
    rw [show 25*n^2*(4*n^2) = 100*n^4 by ring] at first
    rw [show 12*n^2*(4*n^2) = 48*n^4 by ring] at second
    have one := Nat.one_le_pow 4 n positive
    omega
  have point := rationalListLength_le sample.point (12*n) pointSize
  have trace := rationalListLength_le (c.evaluate sample.point) (304*n^4) traceSize
  rw [show sample.point.length = c.inputs.length from width] at point
  rw [show (c.evaluate sample.point).length = c.gates.length from evaluateGates_length ..] at trace
  have p := Nat.mul_le_mul_right (3+12*n) (show c.inputs.length ≤ n by omega)
  have t := Nat.mul_le_mul_right (3+304*n^4) gateCount
  rw [show n*(3+12*n) = 3*n+12*n^2 by ring] at p
  rw [show n*(3+304*n^4) = 3*n+304*n^5 by ring] at t
  have n5 := Nat.pow_le_pow_right (show 0 < n from positive) (show 2 ≤ 5 by decide)
  have one := Nat.one_le_pow 5 n positive
  unfold Sample.encodedLength
  rw [exactTrace]
  change 1 + rationalListLength sample.point + rationalListLength (c.evaluate sample.point) ≤ 500*n^5
  omega

theorem approximate_fits (x : Instance) (valid : x.valid = true) (sample : Sample)
    (checked : sample.check x = true) : (Answer.approximate sample).encodedLength ≤ x.cutoff := by
  have positive : 1 ≤ x.measure := by unfold Instance.measure; omega
  have bound := checkedSample_size x valid sample checked
  have across := Nat.pow_le_pow_right (show 0 < x.measure from positive) (show 5 ≤ 6 by decide)
  have one := Nat.one_le_pow 6 x.measure positive
  rw [Instance.cutoff_eq]
  change 3 + sample.encodedLength ≤ _
  omega

theorem violation_fits (x : Instance) (valid : x.valid = true) (left right : Sample) (axis : Nat)
    (leftOK : left.check x = true) (rightOK : right.check x = true) (axisBound : axis < x.circuit.inputs.length) :
    (Answer.lipschitzViolation left right axis).encodedLength ≤ x.cutoff := by
  have positive : 1 ≤ x.measure := by unfold Instance.measure; omega
  have width : axis ≤ x.measure := by unfold Instance.measure; omega
  have axisSize : Rational.bitCount axis ≤ x.measure+1 :=
    bitCount_pow_bound _ _ (width.trans Nat.lt_two_pow_self.le)
  have l := checkedSample_size x valid left leftOK
  have r := checkedSample_size x valid right rightOK
  have across := Nat.pow_le_pow_right (show 0 < x.measure from positive) (show 5 ≤ 6 by decide)
  have one := Nat.one_le_pow 6 x.measure positive
  have linear : x.measure ≤ x.measure^6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < x.measure from positive) (show 1 ≤ 6 by decide)
  rw [Instance.cutoff_eq]
  change 5 + left.encodedLength + right.encodedLength + (2*Rational.bitCount axis+1) ≤ _
  omega

end TFNP.Brouwer
