import TFNP.Problems.ContinuousLocalOpt.EvaluationSize
import TFNP.Problems.ContinuousLocalOpt.GridSize

/-! # The finite-grid witness fits the bounded problem -/

namespace TFNP.ContinuousLocalOpt

private theorem cutoff_eq (x : Instance) : x.cutoff = 25000 * x.sizeMeasure^12 := by
  unfold Instance.cutoff
  ring

private theorem cutoff_large (x : Instance) : 500000 * x.sizeMeasure^8 ≤ x.cutoff := by
  let n := x.sizeMeasure
  have wide : 4 ≤ n := by
    dsimp [n, Instance.sizeMeasure, Rational.encodedLength]
    omega
  have enough : 256 ≤ n^4 := Nat.pow_le_pow_left wide 4
  have stronger : 500000 ≤ 25000 * n^4 := by omega
  rw [cutoff_eq]
  change 500000 * n^8 ≤ 25000 * n^12
  calc
    _ ≤ (25000 * n^4) * n^8 := Nat.mul_le_mul_right _ stronger
    _ = _ := by ring

private theorem clamp_length (r : Rational) (k : Nat)
    (size : r.encodedLength ≤ k) (minimum : 8 ≤ k) :
    (clamp r).encodedLength ≤ k := by
  unfold clamp
  have hz : Rational.zero.encodedLength ≤ 8 := by
    simp [Rational.encodedLength, Rational.zero, Rational.bitCount]
  have ho : Rational.one.encodedLength ≤ 8 := by
    simp [Rational.encodedLength, Rational.one, Rational.bitCount]
  split
  · exact hz.trans minimum
  · split
    · exact ho.trans minimum
    · exact size

private theorem point_length (p : RationalPoint) (k : Nat)
    (entries : ∀ q ∈ p.coordinates, q.encodedLength ≤ k) : p.encodedLength ≤ 1 + 3 * k := by
  have xx := entries p.x (by simp [RationalPoint.coordinates])
  have yy := entries p.y (by simp [RationalPoint.coordinates])
  have zz := entries p.z (by simp [RationalPoint.coordinates])
  unfold RationalPoint.encodedLength
  omega

private theorem grid_entry_size (x : Instance) (valid : x.data.valid = true)
    (i : GridIndex x.data) (q : Rational) (h : q ∈ (gridCandidate x.data i).coordinates) :
    q.encodedLength ≤ 32 * x.sizeMeasure := by
  let n := x.sizeMeasure
  have bitsPos : 1 ≤ n := one_le_measure x
  have validData := valid
  simp only [InstanceData.valid, Bool.and_eq_true] at validData
  have epsilonValid := validData.1.1.1.2
  have lipschitzValid := validData.1.2
  have epsField : x.data.epsilon.encodedLength ≤ n := by dsimp [n, Instance.sizeMeasure]; omega
  have lipField : x.data.lipschitz.encodedLength ≤ n := by dsimp [n, Instance.sizeMeasure]; omega
  have denEps := (RationalCircuit.fieldBounds x.data.epsilon n epsField).2
  have numL := (RationalCircuit.fieldBounds x.data.lipschitz n lipField).1
  rw [← (Rational.fields_of_valid _ epsilonValid).2] at denEps
  rw [← (Rational.fields_of_valid _ lipschitzValid).1] at numL
  have mesh := meshDenominator_le x.data.epsilon.toRat x.data.lipschitz.toRat n denEps numL
  have bound (j : Fin 3) := gridPoint_encodedLength
    (meshDenominator_pos x.data.epsilon.toRat x.data.lipschitz.toRat) mesh i j
  have eq : q = (gridCandidate x.data i).x ∨ q = (gridCandidate x.data i).y ∨ q = (gridCandidate x.data i).z := by
    simpa only [RationalPoint.coordinates, List.mem_cons, List.mem_nil_iff, or_false] using h
  have exactBound : q.encodedLength ≤ 8 + 4 * (n + n + 2) := by
    rcases eq with rfl | rfl | rfl
    · exact bound 0
    · exact bound 1
    · exact bound 2
  omega

/-- The same answer budget covers any rounded search with the certified
coordinate width. For the violation the first point is the rounded update. -/
theorem roundedAnswers_size (x : Instance) (valid : x.valid = true) :
    (∀ p : RationalPoint, p.inCube = true →
      (∀ q ∈ p.coordinates, q.encodedLength ≤ 32*x.sizeMeasure) →
      (optimumOn x.data p).encodedLength ≤ x.cutoff) ∧
    (∀ p q : RationalPoint, p.inCube = true → q.inCube = true →
      (∀ r ∈ p.coordinates, r.encodedLength ≤ 32*x.sizeMeasure) →
      (∀ r ∈ q.coordinates, r.encodedLength ≤ 32*x.sizeMeasure) →
      (potentialViolationOn x.data q (updateValue x.data p)).encodedLength ≤ x.cutoff) ∧
    (∀ p q : RationalPoint, p.inCube = true → q.inCube = true →
      (∀ r ∈ p.coordinates, r.encodedLength ≤ 32*x.sizeMeasure) →
      (∀ r ∈ q.coordinates, r.encodedLength ≤ 32*x.sizeMeasure) →
      (updateViolationOn x.data p q).encodedLength ≤ x.cutoff) := by
  have instanceFacts := valid
  simp only [Instance.valid, Bool.and_eq_true] at instanceFacts
  obtain ⟨⟨dataValid, potWeights⟩, updWeights⟩ := instanceFacts
  have model := dataValid
  simp only [InstanceData.valid, Bool.and_eq_true, beq_iff_eq] at model
  have potentialWidth := model.1.1.1.1.1.1.1.2
  have updateWidth := model.1.1.1.1.1.2
  let n := x.sizeMeasure
  have nPos : 1 ≤ n := one_le_measure x
  have potMeasure : x.data.potential.measure ≤ n := by dsimp [n, Instance.sizeMeasure]; omega
  have updMeasure : x.data.update.measure ≤ n := by dsimp [n, Instance.sizeMeasure]; omega
  have n4 := Nat.one_le_pow 4 n nPos
  have n8 := Nat.one_le_pow 8 n nPos
  have power {i j : Nat} (h : i ≤ j) : n^i ≤ n^j :=
    Nat.pow_le_pow_right (show 0 < n from nPos) h
  have n_one : n ≤ n^8 := by simpa only [Nat.pow_one] using power (show 1 ≤ 8 by decide)
  have n_four : n^4 ≤ n^8 := power (by decide)
  have n_five : n^5 ≤ n^8 := power (by decide)
  have gridSize (p : RationalPoint)
      (pc : p.inCube = true) (ps : ∀ q ∈ p.coordinates, q.encodedLength ≤ 32*n) : p.encodedLength ≤ 97 * n := by
    have h := point_length _ _ ps
    omega
  have potGrid (p : RationalPoint)
      (pc : p.inCube = true) (ps : ∀ q ∈ p.coordinates, q.encodedLength ≤ 32*n) :
      rationalListLength (x.data.potential.evaluate p.coordinates) ≤ 3328 * n^5 := by
    have h := trace_length_le x.data.potential x.potentialWeights p n (32*n)
      nPos (by omega) potMeasure potentialWidth potWeights pc ps
    rwa [show 104 * (32*n) * n^4 = 3328 * n^5 by ring] at h
  have updGrid (p : RationalPoint)
      (pc : p.inCube = true) (ps : ∀ q ∈ p.coordinates, q.encodedLength ≤ 32*n) :
      rationalListLength (x.data.update.evaluate p.coordinates) ≤ 3328 * n^5 := by
    have h := trace_length_le x.data.update x.updateWeights p n (32*n)
      nPos (by omega) updMeasure updateWidth updWeights pc ps
    rwa [show 104 * (32*n) * n^4 = 3328 * n^5 by ring] at h
  have updEntries (p : RationalPoint)
      (pc : p.inCube = true) (ps : ∀ q ∈ p.coordinates, q.encodedLength ≤ 32*n) :
      ∀ q ∈ (updateValue x.data p).coordinates, q.encodedLength ≤ 3200 * n^4 := by
    intro q h
    have eq : q = (updateValue x.data p).x ∨
        q = (updateValue x.data p).y ∨
        q = (updateValue x.data p).z := by
      simpa only [RationalPoint.coordinates, List.mem_cons, List.mem_nil_iff, or_false] using h
    have bound (j : Nat) :
        (onOutput x.data.update (x.data.update.evaluate p.coordinates) j).encodedLength
          ≤ 3200 * n^4 := by
      apply clamp_length
      · have entries := trace_entries_le x.data.update x.updateWeights p n (32*n)
          nPos (by omega) updMeasure updateWidth updWeights pc
          ps (x.data.update.outputs[j]?.getD 0)
        rwa [show 100 * (32*n) * n^3 = 3200 * n^4 by ring] at entries
      · omega
    rcases eq with rfl | rfl | rfl
    · exact bound 0
    · exact bound 1
    · exact bound 2
  have potAtUpdate (p : RationalPoint)
      (pc : p.inCube = true) (ps : ∀ q ∈ p.coordinates, q.encodedLength ≤ 32*n) :
      rationalListLength (x.data.potential.evaluate
        (updateValue x.data p).coordinates) ≤ 332800 * n^8 := by
    have n_le_n4 : n ≤ n^4 := by simpa only [Nat.pow_one] using power (show 1 ≤ 4 by decide)
    have h := trace_length_le x.data.potential x.potentialWeights
      (updateValue x.data p) n (3200*n^4) nPos (by omega)
      potMeasure potentialWidth potWeights (updateCube _ _) (updEntries p pc ps)
    rwa [show 104 * (3200*n^4) * n^4 = 332800 * n^8 by ring] at h
  have updSize (p : RationalPoint)
      (pc : p.inCube = true) (ps : ∀ q ∈ p.coordinates, q.encodedLength ≤ 32*n) :
      (updateValue x.data p).encodedLength ≤ 9601 * n^4 := by
    have h := point_length _ _ (updEntries p pc ps)
    omega
  have chooseOpt (p : RationalPoint)
      (pc : p.inCube = true) (ps : ∀ q ∈ p.coordinates, q.encodedLength ≤ 32*n) : (optimumOn x.data p).encodedLength ≤ x.cutoff := by
    have a := gridSize p pc ps
    have b := potGrid p pc ps
    have c := updGrid p pc ps
    have d := potAtUpdate p pc ps
    have bound := cutoff_large x
    change 500000 * n^8 ≤ x.cutoff at bound
    change 3 + p.encodedLength +
      rationalListLength (x.data.potential.evaluate p.coordinates) +
      rationalListLength (x.data.update.evaluate p.coordinates) +
      rationalListLength (x.data.potential.evaluate (updateValue x.data p).coordinates)
        ≤ x.cutoff
    omega
  have chooseViolation (p q : RationalPoint) (pc : p.inCube = true) (qc : q.inCube = true)
      (ps : ∀ r ∈ p.coordinates, r.encodedLength ≤ 32*n) (qs : ∀ r ∈ q.coordinates, r.encodedLength ≤ 32*n) : (potentialViolationOn x.data q
      (updateValue x.data p)).encodedLength ≤ x.cutoff := by
    have a := gridSize q qc qs
    have b := updSize p pc ps
    have c := potGrid q qc qs
    have d := potAtUpdate p pc ps
    have bound := cutoff_large x
    change 500000 * n^8 ≤ x.cutoff at bound
    change 5 + q.encodedLength +
      (updateValue x.data p).encodedLength +
      rationalListLength (x.data.potential.evaluate q.coordinates) +
      rationalListLength (x.data.potential.evaluate (updateValue x.data p).coordinates)
        ≤ x.cutoff
    omega
  refine ⟨chooseOpt,chooseViolation,?_⟩
  intro p q pc qc ps qs
  have a := gridSize p pc ps
  have b := gridSize q qc qs
  have c := updGrid p pc ps
  have d := updGrid q qc qs
  have bound := cutoff_large x
  change 500000 * n^8 ≤ x.cutoff at bound
  change 5 + p.encodedLength + q.encodedLength +
    rationalListLength (x.data.update.evaluate p.coordinates) +
    rationalListLength (x.data.update.evaluate q.coordinates) ≤ x.cutoff
  omega

theorem total_bounded : Total problem := by
  intro x
  change ∃ a, IsSolution x a
  by_cases valid : x.valid = true
  · have instanceFacts := valid
    simp only [Instance.valid, Bool.and_eq_true] at instanceFacts
    have dataValid := instanceFacts.1.1
    have gridCube (i : GridIndex x.data) : (gridCandidate x.data i).inCube = true :=
      fromPoint_inCube _ (gridPoint_inCube (meshDenominator_pos _ _) i)
    have gridSize := grid_entry_size x dataValid
    have bad : AnswerData.invalidInstance.encodedLength ≤ x.cutoff := by
      have bound := cutoff_large x
      have pos := Nat.one_le_pow 8 _ (one_le_measure x)
      change 1 ≤ x.cutoff
      omega
    have sizes := roundedAnswers_size x valid
    have chooseOpt (i : GridIndex x.data) : (optimumOn x.data (gridCandidate x.data i)).encodedLength ≤ x.cutoff :=
      sizes.1 _ (gridCube i) (gridSize i)
    have chooseViolation (i j : GridIndex x.data) :
        (potentialViolationOn x.data (gridCandidate x.data j)
          (updateValue x.data (gridCandidate x.data i))).encodedLength ≤ x.cutoff :=
      sizes.2.1 _ _ (gridCube i) (gridCube j) (gridSize i) (gridSize j)
    obtain ⟨a, modelSolution, size⟩ := exists_checked_with x.data
      (fun a => a.encodedLength ≤ x.cutoff) bad chooseOpt chooseViolation
    refine ⟨a, ?_⟩
    cases a with
    | invalidInstance => simp [check, dataValid] at modelSolution
    | optimum _ _ _ _ => simp [IsSolution, checkBounded, valid, size, modelSolution]
    | potentialViolation _ _ _ _ => simp [IsSolution, checkBounded, valid, size, modelSolution]
    | updateViolation _ _ _ _ => simp [IsSolution, checkBounded, valid, size, modelSolution]
  · exact ⟨.invalidInstance, by simp [IsSolution, checkBounded, valid]⟩

end TFNP.ContinuousLocalOpt
