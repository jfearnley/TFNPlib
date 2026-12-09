import TFNP.Problems.ContinuousLocalOpt.EvaluationSize
import TFNP.Reductions.LinearFixpointToEndOfLine.DenseRecoverySize
import TFNP.Reductions.LinearFixpointToEndOfLine.LinearTracePrecision
import TFNP.Reductions.LinearFixpointToEndOfLine.MeshPowerBound
import TFNP.Reductions.LinearFixpointToEndOfLine.RecoverCircuitRegion

/-!
# Sizes of the recovered circuit coordinates

The grid denominator and the literal denominators give a shared base
for the sample trace. Basis correction adds one determinant factor.
The recovered gate values then inherit the magnitude bound of an
evaluation on the unit cube.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt LinearSystem

theorem kuhnPoint_denominator_dvd {n : Nat} (mesh : Nat) (s : Kuhn.Simplex n) (k : Fin (n+1))
    (q : Rational) (present : q ∈ kuhnPoint mesh s k) : q.denominator ∣ mesh := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp present
  let raw : Rational := ⟨Int.ofNat v,mesh⟩
  have normal := (Rational.fields_of_valid raw.normalize (Rational.normalize_valid _)).2
  rw [Rational.normalize_toRat] at normal
  simp only [raw, Rational.toRat, Rat.mkRat_eq_divInt] at normal
  have relation := Rat.den_dvd (Int.ofNat v) (Int.ofNat mesh)
  change ((Rat.divInt (Int.ofNat v) (mesh : Int)).den : Int) ∣ (mesh : Int) at relation
  rw [normal] at relation
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr relation

private theorem circuitBits (x : Instance) (valid : x.valid = true) :
    x.circuit.valid = true ∧ x.circuit.inputs.length = x.circuit.outputs.length ∧ LinearBlock 0 x.circuit.gates := by
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at valid
  have weights := valid.1.1
  simp only [Circuit.checkWeights, Bool.and_eq_true] at weights
  exact ⟨weights.1.1, valid.1.2, linearBlock_of_check _ valid.2⟩

theorem recoverCircuitRegion_denominator_le (x : Instance) (valid : x.valid = true)
    (sample : List Rational) (width : sample.length = x.circuit.inputs.length)
    (unit : sample.all inUnit = true)
    (divides : ∀ q ∈ sample, q.denominator ∣ gridMesh x.circuit)
    (q : Rational) (returned : q ∈ recoverCircuitRegion x.circuit sample) :
    q.denominator ≤ 2^(1289*x.sizeMeasure^6) := by
  let N := x.sizeMeasure
  let c := x.circuit
  let mesh := gridMesh c
  let field := CircuitRegionBounds.fieldWidth c
  let sampleTrace := c.evaluate sample
  let both := sample ++ sampleTrace
  let dense := computeDenseConstraints (c,sampleTrace)
  obtain ⟨cValid, square, linear⟩ := circuitBits x valid
  have positive : 0 < N := sizeMeasure_pos x
  have gateCap : c.gates.length ≤ N := c.gates_length_le.trans (by change c.measure ≤ c.measure+c.inputs.length+1; omega)
  have colCap : CircuitRegionBounds.columns c ≤ N := by
    have g := c.gates_length_le
    change c.inputs.length+c.gates.length ≤ c.measure+c.inputs.length+1
    omega
  have p24 : N^2 ≤ N^4 := Nat.pow_le_pow_right positive (by decide)
  have p45 : N^4 ≤ N^5 := Nat.pow_le_pow_right positive (by decide)
  have p36 : N^3 ≤ N^6 := Nat.pow_le_pow_right positive (by decide)
  have meshCap : mesh ≤ 2^(1200*N^4) := Nat.pow_le_pow_right (by decide) (gridExponent_le_power x square)
  have litCap : literalDenominatorProduct c ≤ 2^(N^2) := by
    apply (literalDenominatorProduct_le c).trans
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_two]
    exact Nat.mul_le_mul (by change c.measure ≤ c.measure+c.inputs.length+1; omega) gateCap
  let base := mesh * literalDenominatorProduct c
  have baseCap : base ≤ 2^(1201*N^4) := by
    calc
      _ ≤ 2^(1200*N^4) * 2^(N^2) := Nat.mul_le_mul meshCap litCap
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have each (value : Rational) (present : value ∈ both) : value.denominator ≤ 2^(1201*N^5) := by
    rcases List.mem_append.mp present with fromPoint | fromTrace
    · have den := (Nat.le_of_dvd (gridMesh_positive c) (divides value fromPoint)).trans meshCap
      exact den.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp fromTrace
      have insideGate : i < c.gates.length := by simpa [sampleTrace, Circuit.evaluate] using inside
      have precision := Circuit.linearTrace_precision c cValid linear sample width unit mesh divides i insideGate
      have exactRead : read sampleTrace i = value := by
        rw [RationalCircuit.read, List.getElem?_eq_getElem inside, Option.getD_some, same]
      have canonical := c.evaluated_read_valid sample i
      change (read sampleTrace i).valid = true at canonical
      rw [exactRead] at canonical
      have factor := precision.2.1
      change (read sampleTrace i).toRat.den ∣ base^c.gates.length at factor
      rw [exactRead, (Rational.fields_of_valid value canonical).2] at factor
      have basePos : 0 < base := Nat.mul_pos (gridMesh_positive c) (literalDenominatorProduct_pos c cValid)
      calc
        _ ≤ base^c.gates.length := Nat.le_of_dvd (Nat.pow_pos basePos) factor
        _ ≤ (2^(1201*N^4))^c.gates.length := Nat.pow_le_pow_left baseCap _
        _ ≤ _ := by
          rw [← pow_mul]
          apply Nat.pow_le_pow_right (by decide)
          exact (Nat.mul_le_mul_left _ gateCap).trans_eq (by ring)
  have len : both.length = CircuitRegionBounds.columns c := by
    have inputWidth : sample.length = c.inputs.length := width
    simp [both, sampleTrace, Circuit.evaluate, CircuitRegionBounds.columns, inputWidth]
  have sampleProduct : (both.map Rational.denominator).prod ≤ 2^(1201*N^6) := by
    have eachDen (d : Nat) (h : d ∈ both.map Rational.denominator) : d ≤ 2^(1201*N^5) := by
      obtain ⟨value, present, rfl⟩ := List.mem_map.mp h
      exact each value present
    have h := natList_prod_le_pow _ _ eachDen
    rw [List.length_map, ← pow_mul] at h
    apply h.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [len]
    exact (Nat.mul_le_mul_left _ colCap).trans_eq (by ring)
  have sampleValid : ∀ value ∈ both, value.valid = true := by
    intro value h
    rcases List.mem_append.mp h with atPoint | atTrace
    · exact ((inUnit_iff _).mp (List.all_eq_true.mp unit value atPoint)).1
    · obtain ⟨j, eq⟩ := List.getElem?_of_mem atTrace
      have canonical := c.evaluated_read_valid sample j
      change (read sampleTrace j).valid = true at canonical
      simpa only [RationalCircuit.read, eq, Option.getD_some] using canonical
  have fit (row : DenseConstraint) (present : row ∈ dense) :
      row.coefficients.length = both.length ∧
      (row.rhs.valid = true ∧ row.rhs.numerator.natAbs ≤ 2^field ∧ row.rhs.denominator ≤ 2^field) ∧
      ∀ a ∈ row.coefficients, a.valid = true ∧ a.numerator.natAbs ≤ 2^field ∧ a.denominator ≤ 2^field := by
    rw [len]
    exact computeDenseConstraints_bounded c sampleTrace cValid square (c.evaluated_read_valid sample) row present
  have maxCorrectionExponent : (both.length+field*(both.length+2))*both.length ≤ 88*N^6 := by
    rw [len]
    have cap : field*(CircuitRegionBounds.columns c+2) ≤ 87*N^2 := clearedWidth_le x
    have h := Nat.mul_le_mul (Nat.add_le_add colCap cap) colCap
    rw [show (N+87*N^2)*N = N^2+87*N^3 by ring] at h
    have p23 : N^2 ≤ N^3 := Nat.pow_le_pow_right positive (by decide)
    omega
  have initial := solveDenseRegion_denominator_le dense both field sampleValid fit q returned
  refine initial.trans (le_trans (Nat.mul_le_mul sampleProduct
    (Nat.pow_le_pow_right (by decide) maxCorrectionExponent)) ?_)
  rw [← pow_add, show 1201*N^6+88*N^6 = 1289*N^6 by ring]

private theorem recoveredGate_magnitude (x : Instance) (valid : x.valid = true) (point : List Rational)
    (width : point.length = x.circuit.inputs.length) (unit : point.all inUnit = true)
    (q : Rational) (member : q ∈ x.circuit.evaluate point) :
    |q.toRat| ≤ (2 : Rat)^(2*x.sizeMeasure^2) := by
  let c := x.circuit
  let N := x.sizeMeasure
  let baseDen := (point.map Rational.denominator).prod
  obtain ⟨cValid, _, linear⟩ := circuitBits x valid
  have divides (r : Rational) (h : r ∈ point) : r.denominator ∣ baseDen :=
    List.dvd_prod (List.mem_map.mpr ⟨r,h,rfl⟩)
  obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp member
  have hi : i < c.gates.length := by simpa only [Circuit.evaluate, evaluateGates_length] using inside
  have precision := (Circuit.linearTrace_precision c cValid linear point width unit baseDen divides i hi).2.2
  have readEq : read (c.evaluate point) i = q := by
    rw [RationalCircuit.read, List.getElem?_eq_getElem inside, Option.getD_some, same]
  rw [readEq] at precision
  refine precision.trans (pow_le_pow_right₀ (by decide) ?_)
  have m : c.measure ≤ N := by change c.measure ≤ c.measure+c.inputs.length+1; omega
  have g := c.gates_length_le.trans m
  exact (Nat.mul_le_mul (show c.measure+c.gates.length ≤ 2*N by omega) g).trans_eq (by ring)

private theorem encodedLength_of_small_fields (q : Rational) (valid : q.valid = true) (d m : Nat)
    (smallDen : q.denominator ≤ 2^d) (smallValue : |q.toRat| ≤ (2 : Rat)^m) :
    q.encodedLength ≤ 8 + 2*(m+d) + 2*d := by
  have positive : (0 : Rat) < q.denominator := by
    exact_mod_cast ((Rational.valid_iff q).mp valid).1
  have numerator : (q.numerator.natAbs : Rat) = |q.toRat| * q.denominator := by
    rw [Rational.toRat_eq_div, abs_div, abs_of_pos positive, ← Int.cast_abs, ← Nat.cast_natAbs,
      div_mul_cancel₀ _ positive.ne']
  have den : (q.denominator : Rat) ≤ (2 : Rat)^d := by exact_mod_cast smallDen
  have bound : (q.numerator.natAbs : Rat) ≤ (2 : Rat)^(m+d) := by
    rw [numerator, pow_add]
    exact mul_le_mul smallValue den positive.le (by positivity)
  have num : q.numerator.natAbs ≤ 2^(m+d) := by exact_mod_cast bound
  have widthNum := bitCount_pow_bound q.numerator.natAbs _ num
  have widthDen := bitCount_pow_bound q.denominator _ smallDen
  unfold Rational.encodedLength
  omega

theorem recoverCircuitAnswer_size (x : Instance) (valid : x.valid = true) (sample : List Rational)
    (width : sample.length = x.circuit.inputs.length) (unit : sample.all inUnit = true)
    (divides : ∀ q ∈ sample, q.denominator ∣ gridMesh x.circuit)
    (residual : ∀ i < x.circuit.outputs.length,
      |(onOutput x.circuit (x.circuit.evaluate sample) i).toRat - (read sample i).toRat| ≤
        rationalSampleTolerance (computeConstraints (x.circuit,x.circuit.evaluate sample)).length
          (CircuitRegionBounds.columns x.circuit) (CircuitRegionBounds.fieldWidth x.circuit)) :
    (recoverCircuitAnswer x.circuit sample).encodedLength ≤ x.cutoff := by
  let N := x.sizeMeasure
  let c := x.circuit
  let point := recoverCircuitPoint c sample
  let wires := recoverCircuitTrace c sample
  let combined := recoverCircuitRegion c sample
  have positive : 0 < N := sizeMeasure_pos x
  have p26 : N^2 ≤ N^6 := Nat.pow_le_pow_right positive (by decide)
  have one6 : 1 ≤ N^6 := Nat.one_le_pow _ _ positive
  have sampleValid : sample.all Rational.valid = true :=
    List.all_eq_true.mpr fun q h => ((inUnit_iff _).mp (List.all_eq_true.mp unit q h)).1
  obtain ⟨cube, wireEq, _⟩ := recoverCircuitAnswer_semantics x valid sample width unit residual
  have pw : point.length = c.inputs.length := recoverCircuitPoint_length c sample width
  have ww : wires.length = c.gates.length := recoverCircuitTrace_length c sample width
  have splitEq : point ++ wires = combined := List.take_append_drop _ _
  have each (q : Rational) (h : q ∈ combined) : q.encodedLength ≤ 5170*N^6 := by
    have canon := recoverCircuitRegion_valid c sample sampleValid q h
    have den := recoverCircuitRegion_denominator_le x valid sample width unit divides q h
    have magnitude : |q.toRat| ≤ (2 : Rat)^(2*N^2) := by
      rw [← splitEq] at h
      rcases List.mem_append.mp h with fromPoint | fromTrace
      · have ⟨_, lower, upper⟩ := (inUnit_iff q).mp (List.all_eq_true.mp cube q fromPoint)
        rw [abs_of_nonneg lower]
        exact upper.trans (one_le_pow₀ (by decide))
      · change recoverCircuitTrace x.circuit sample = x.circuit.evaluate (recoverCircuitPoint x.circuit sample) at wireEq
        have hWire : wires = c.evaluate point := wireEq
        rw [hWire] at fromTrace
        exact recoveredGate_magnitude x valid point pw cube q fromTrace
    have bound := encodedLength_of_small_fields q canon (1289*N^6) (2*N^2) den magnitude
    omega
  have pointBound := rationalListLength_le point (5170*N^6) (fun q h => each q (List.mem_of_mem_take h))
  have wireBound := rationalListLength_le wires (5170*N^6) (fun q h => each q (List.mem_of_mem_drop h))
  rw [Instance.cutoff_eq]
  change 3+rationalListLength point+rationalListLength wires ≤ 10000*N^8
  have cSize : point.length + wires.length ≤ N := by
    rw [pw,ww]
    have g := c.gates_length_le
    change c.inputs.length+c.gates.length ≤ c.measure+c.inputs.length+1
    omega
  have sumBound := Nat.add_le_add pointBound wireBound
  have product := Nat.mul_le_mul_right (3+5170*N^6) cSize
  rw [Nat.add_mul, show N*(3+5170*N^6) = 3*N+5170*N^7 by ring] at product
  have p17 : N ≤ N^7 := by
    simpa only [pow_one] using Nat.pow_le_pow_right positive (show 1 ≤ 7 by decide)
  have one7 : 1 ≤ N^7 := Nat.one_le_pow _ _ positive
  have p78 : N^7 ≤ N^8 := Nat.pow_le_pow_right positive (by decide)
  omega

theorem gridEndpointAnswer_correct (x : Instance) (valid : x.valid = true)
    (dimension : 0 < x.circuit.inputs.length) (cell : Kuhn.GridCell x.circuit.inputs.length (gridSide x.circuit))
    (outgoing : Bool) (notStart : cell ≠ Kuhn.GridCell.start x.circuit.inputs.length (gridSide x.circuit))
    (broken : (cell.step (gridColorFamily x.circuit dimension) (gridSide_positive x.circuit dimension) outgoing).step
      (gridColorFamily x.circuit dimension) (gridSide_positive x.circuit dimension) (!outgoing) ≠ cell) :
    IsSolution x (recoverCircuitAnswer x.circuit (gridEndpointPoint x.circuit cell)) := by
  obtain ⟨cValid,square,linear⟩ := circuitBits x valid
  obtain ⟨width, unit, residual⟩ := gridEndpoint_sample x.circuit dimension cValid linear square cell outgoing notStart broken
  let sample := gridEndpointPoint x.circuit cell
  have divides (q : Rational) (h : q ∈ sample) : q.denominator ∣ gridMesh x.circuit :=
    kuhnPoint_denominator_dvd _ _ _ q h
  exact recoverCircuitAnswer_correct x valid sample width unit residual
    (recoverCircuitAnswer_size x valid sample width unit divides residual)

end TFNP.LinearFixpoint
