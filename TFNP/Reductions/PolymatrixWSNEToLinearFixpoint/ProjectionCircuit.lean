import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.Projection
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.Sort
import TFNP.Data.RationalSize

/-! # The simplex projection circuit -/

namespace TFNP.Polymatrix

open RationalCircuit

private def prefixWidth : Nat := 5

private def prefixStart (fresh i : Nat) : Nat := fresh + 2 + prefixWidth * i

private def sumPin (fresh k : Nat) : Nat := if k == 0 then fresh else prefixStart fresh (k - 1)

private def maxPin (fresh k : Nat) : Nat := if k == 0 then fresh else prefixStart fresh (k - 1) + 4

private def reciprocal (i : Nat) : Rational := ⟨1, i + 1⟩

private theorem reciprocal_valid (i : Nat) : (reciprocal i).valid = true := by
  simp [reciprocal, TFNP.Rational.valid_iff]

private theorem reciprocal_value (i : Nat) : (reciprocal i).toRat = 1 / (i + 1 : Nat) := by
  simp [reciprocal, TFNP.Rational.toRat_eq_div]

private def prefixRow (fresh : Nat) (sorted : List Nat) (i : Nat) : List Gate :=
  let start := prefixStart fresh i
  let wire := sorted[i]?.getD 0
  [.add (sumPin fresh i) wire, .sub start (fresh + 1), .constant (reciprocal i), .mul (start + 1) (start + 2),
    .max (if i == 0 then start + 3 else maxPin fresh i) (start + 3)]

/-- Emit the maximum of the candidate thresholds for the nonempty prefixes. -/
def thresholdGates (fresh : Nat) (sorted : List Nat) : List Gate :=
  [.constant Rational.zero, .constant Rational.one] ++
    (List.range sorted.length).flatMap (prefixRow fresh sorted)

def thresholdPin (fresh count : Nat) : Nat := maxPin fresh count

theorem thresholdGates_length (fresh : Nat) (sorted : List Nat) :
    (thresholdGates fresh sorted).length = 2 + 5 * sorted.length := by
  have count (rows : List Nat) : (rows.flatMap (prefixRow fresh sorted)).length = 5 * rows.length := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      simp only [List.flatMap_cons, List.length_append, prefixRow, List.length_cons, List.length_nil, ih, Nat.mul_succ]
      omega
  simp only [thresholdGates, List.length_append, List.length_cons, List.length_nil, count, List.length_range]

theorem thresholdPin_bound (fresh : Nat) (sorted : List Nat) :
    thresholdPin fresh sorted.length < fresh + (thresholdGates fresh sorted).length := by
  rw [thresholdGates_length]
  simp only [thresholdPin, maxPin, prefixStart, prefixWidth, beq_iff_eq]
  split <;> omega

private theorem prefixRow_valid (ports fresh : Nat) (sorted : List Nat) (i : Nat) (hi : i < sorted.length)
    (prior : ∀ w ∈ sorted, w < fresh) : validGates ports (prefixStart fresh i) (prefixRow fresh sorted i) = true := by
  have wire : sorted[i]?.getD 0 < fresh := by
    simp only [List.getElem?_eq_getElem hi, Option.getD_some]
    exact prior _ (List.getElem_mem hi)
  have sumBelow : sumPin fresh i < prefixStart fresh i := by
    by_cases zero : i = 0
    · simp [sumPin, zero, prefixStart]
    · simp only [sumPin, beq_iff_eq, zero, ↓reduceIte, prefixStart, prefixWidth]
      omega
  have maxBelow : (if i == 0 then prefixStart fresh i + 3 else maxPin fresh i) < prefixStart fresh i + 4 := by
    by_cases zero : i = 0
    · simp [zero]
    · simp only [maxPin, beq_iff_eq, zero, ↓reduceIte, prefixStart, prefixWidth]
      omega
  simp only [prefixRow, validGates, Gate.ready, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨sumBelow, by simp only [prefixStart]; omega⟩,
    ⟨⟨by omega, by simp only [prefixStart]; omega⟩,
      ⟨reciprocal_valid i,
        ⟨⟨by omega, by omega⟩, ⟨⟨by simpa only [Nat.add_assoc] using maxBelow, by omega⟩, True.intro⟩⟩⟩⟩⟩

theorem thresholdGates_valid (ports fresh : Nat) (sorted : List Nat) (prior : ∀ w ∈ sorted, w < fresh) :
    validGates ports fresh (thresholdGates fresh sorted) = true := by
  have rows := validGates_rangeBlocks (ports := ports) (base := fresh + 2) (stride := prefixWidth)
    (first := 0) (count := sorted.length) (blocks := prefixRow fresh sorted) (fun _ => rfl) (by
      intro i hi
      have within : i < sorted.length := by simpa only [Nat.zero_add] using (List.mem_range'_1.mp hi).2
      exact prefixRow_valid ports fresh sorted i within prior)
  rw [thresholdGates, validGates_append, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · simp [validGates, Gate.ready, Rational.zero, Rational.one, TFNP.Rational.valid_iff]
  · simpa only [Nat.mul_zero, Nat.add_zero, List.length_cons, List.length_nil, List.range_eq_range'] using rows

private theorem rowEvaluated (ports values : Nat → Rat) (fresh : Nat) (sorted : List Nat)
    (evaluated : Evaluated ports values fresh (thresholdGates fresh sorted)) :
    ∀ i < sorted.length, Evaluated ports values (prefixStart fresh i) (prefixRow fresh sorted i) := by
  have after : Evaluated ports values (fresh + 2 + prefixWidth * 0)
      ((List.range' 0 sorted.length).flatMap (prefixRow fresh sorted)) := by
    simpa only [Nat.mul_zero, Nat.add_zero, List.length_cons, List.length_nil, List.range_eq_range'] using evaluated.append.2
  intro i hi
  exact Evaluated.rangeBlocks (blocks := prefixRow fresh sorted) (stride := prefixWidth) (fun _ => rfl) after i
    (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using hi⟩)

private theorem sums (ports values : Nat → Rat) (fresh : Nat) (sorted : List Nat)
    (evaluated : Evaluated ports values fresh (thresholdGates fresh sorted)) :
    ∀ k ≤ sorted.length, values (sumPin fresh k) = ((sorted.map values).take k).sum := by
  have rows := rowEvaluated ports values fresh sorted evaluated
  intro k
  induction k with
  | zero =>
    intro _
    have init : values fresh = (Rational.zero).toRat := evaluated 0 (by simp [thresholdGates])
    simpa only [sumPin, beq_self_eq_true, ↓reduceIte, List.take_zero, List.sum_nil, Rational.toRat_zero] using init
  | succ k ih =>
    intro hk
    have h : k < sorted.length := by omega
    have row := rows k h
    have next := row 0 (by simp [prefixRow])
    have read : values (prefixStart fresh k) = values (sumPin fresh k) + values sorted[k] := by
      simpa only [Nat.add_zero, prefixRow, List.getElem_cons_zero, Gate.eval,
        List.getElem?_eq_getElem h, Option.getD_some] using next
    have field : k < (sorted.map values).length := by simpa only [List.length_map] using h
    rw [List.sum_take_succ _ k field, List.getElem_map]
    rw [ih (by omega)] at read
    simpa only [sumPin, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel] using read

private theorem candidateValues (ports values : Nat → Rat) (fresh : Nat) (sorted : List Nat)
    (evaluated : Evaluated ports values fresh (thresholdGates fresh sorted)) :
    ∀ i < sorted.length, values (prefixStart fresh i + 3) = prefixThreshold (sorted.map values) (i + 1) := by
  have rows := rowEvaluated ports values fresh sorted evaluated
  have one : values (fresh + 1) = (Rational.one).toRat := evaluated 1 (by simp [thresholdGates])
  have totals := sums ports values fresh sorted evaluated
  intro i hi
  have row := rows i hi
  let base := prefixStart fresh i
  have total : values base = ((sorted.map values).take (i + 1)).sum := by
    simpa only [base, sumPin, beq_iff_eq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] using totals (i + 1) (Nat.succ_le_of_lt hi)
  have balance : values (base + 1) = values base - values (fresh + 1) := row 1 (by simp [prefixRow])
  have fraction : values (base + 2) = (reciprocal i).toRat := row 2 (by simp [prefixRow])
  have ratio : values (base + 3) = values (base + 1) * values (base + 2) := row 3 (by simp [prefixRow])
  change values (base + 3) = _
  rw [ratio, balance, fraction, one, total, reciprocal_value, Rational.toRat_one, prefixThreshold]
  simp only [div_eq_mul_inv, one_mul]

private theorem chosenPrefix (ports values : Nat → Rat) (fresh : Nat) (sorted : List Nat)
    (evaluated : Evaluated ports values fresh (thresholdGates fresh sorted)) :
    ∀ k, 0 < k → k ≤ sorted.length → ∃ i, 0 < i ∧ i ≤ k ∧
      values (maxPin fresh k) = prefixThreshold (sorted.map values) i ∧
      ∀ j, 0 < j → j ≤ k → prefixThreshold (sorted.map values) j ≤ values (maxPin fresh k) := by
  have rows := rowEvaluated ports values fresh sorted evaluated
  have choices := candidateValues ports values fresh sorted evaluated
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ hk
    have within : k < sorted.length := by omega
    have value := choices k within
    have read := rows k within 4 (by simp [prefixRow])
    have step : values (maxPin fresh (k + 1)) = max
        (values (if k == 0 then prefixStart fresh k + 3 else maxPin fresh k))
        (values (prefixStart fresh k + 3)) := by
      exact read
    by_cases zero : k = 0
    · subst k
      rw [step]
      simp only [beq_self_eq_true, ↓reduceIte, max_self, value]
      refine ⟨1, by decide, by decide, rfl, fun j hj bound => ?_⟩
      have eq : j = 1 := by omega
      rw [eq]
    · obtain ⟨i, ipos, ile, origin, prior⟩ := ih (Nat.pos_of_ne_zero zero) (by omega)
      rw [step]
      simp only [beq_iff_eq, zero, ↓reduceIte, value]
      let old := values (maxPin fresh k)
      let new := prefixThreshold (sorted.map values) (k + 1)
      have upper (j : Nat) (hj : 0 < j) (limit : j ≤ k + 1) :
          prefixThreshold (sorted.map values) j ≤ max old new := by
        by_cases atLast : j = k + 1
        · subst j
          exact le_max_right ..
        · exact (prior j hj (by omega)).trans (le_max_left ..)
      rcases max_choice old new with h | h
      · exact ⟨i, ipos, by omega, h.trans origin, upper⟩
      · exact ⟨k + 1, by omega, Nat.le_refl _, h, upper⟩

/-- The threshold wire computes the largest nonempty prefix threshold. -/
theorem thresholdGates_correct (ports values : Nat → Rat) (fresh : Nat) (sorted : List Nat)
    (h : Evaluated ports values fresh (thresholdGates fresh sorted)) (nonempty : sorted ≠ []) :
    values (thresholdPin fresh sorted.length) = projectionThreshold (sorted.map values) := by
  have n : 0 < sorted.length := List.length_pos_iff.mpr nonempty
  obtain ⟨k, kp, kb, computes, max⟩ := chosenPrefix ports values fresh sorted h sorted.length n (Nat.le_refl _)
  let candidates := (List.range' 1 (sorted.map values).length).map (prefixThreshold (sorted.map values))
  have mem : values (maxPin fresh sorted.length) ∈ candidates := by
    refine List.mem_map.mpr ⟨k, List.mem_range'_1.mpr ⟨by omega, ?_⟩, computes.symm⟩
    simp only [List.length_map]
    omega
  have candidateMax : candidates.max? = some (values (maxPin fresh sorted.length)) := by
    apply List.max?_eq_some_iff.mpr
    refine ⟨mem, ?_⟩
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have inside := List.mem_range'_1.mp hi
    simp only [List.length_map] at inside
    exact max i (by omega) (by omega)
  change _ = candidates.max?.getD 0
  rw [candidateMax, Option.getD_some]
  rfl

private def clampStart (fresh : Nat) (sorted : List Nat) : Nat := fresh + 2 + prefixWidth * sorted.length

private def clampRow (fresh : Nat) (sorted original : List Nat) (i : Nat) : List Gate :=
  let start := clampStart fresh sorted + 2 * i
  [.sub (original[i]?.getD 0) (thresholdPin fresh sorted.length), .max fresh start]

/-- Subtract the threshold from the original scores and clip below at zero. -/
def projectionGates (fresh : Nat) (sorted original : List Nat) : List Gate :=
  thresholdGates fresh sorted ++ (List.range original.length).flatMap (clampRow fresh sorted original)

private theorem bitCount_le_self (n : Nat) : Rational.bitCount n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Rational.bitCount]
    split
    · exact Nat.zero_le _
    · rename_i nonzero
      have below := Nat.div_lt_self (Nat.pos_of_ne_zero nonzero) (by decide : 1 < 2)
      exact Nat.succ_le_of_lt ((ih _ below).trans_lt below)

theorem projectionGates_literal_le (fresh : Nat) (sorted original : List Nat) {q : Rational}
    (member : Gate.constant q ∈ projectionGates fresh sorted original) : q.encodedLength ≤ 8 + 2 * sorted.length := by
  rcases List.mem_append.mp member with threshold | clamp
  · rcases List.mem_append.mp threshold with seed | rows
    · have value : q = Rational.zero ∨ q = Rational.one := by simpa using seed
      rcases value with rfl | rfl
      · have size : Rational.zero.encodedLength ≤ 8 := by simp [Rational.encodedLength, Rational.zero, Rational.bitCount]
        exact size.trans (Nat.le_add_right ..)
      · have size : Rational.one.encodedLength ≤ 8 := by simp [Rational.encodedLength, Rational.one, Rational.bitCount]
        exact size.trans (Nat.le_add_right ..)
    · obtain ⟨i, hi, row⟩ := List.mem_flatMap.mp rows
      have eq : q = reciprocal i := by simpa [prefixRow] using row
      rw [eq]
      change 4 + 2 * Rational.bitCount 1 + 2 * Rational.bitCount (i + 1) ≤ _
      have pos := List.mem_range.mp hi
      have unit := bitCount_le_self 1
      have cap := bitCount_le_self (i + 1)
      omega
  · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp clamp
    simp [clampRow] at h

def projectionPins (fresh : Nat) (sorted original : List Nat) : List Nat :=
  (List.range original.length).map fun i => clampStart fresh sorted + 2 * i + 1

private theorem clampStart_eq (fresh : Nat) (sorted : List Nat) :
    clampStart fresh sorted = fresh + (thresholdGates fresh sorted).length := by
  rw [thresholdGates_length]
  simp only [clampStart, prefixWidth, Nat.add_assoc]

theorem projectionGates_length (fresh : Nat) (sorted original : List Nat) :
    (projectionGates fresh sorted original).length = 2 + 5 * sorted.length + 2 * original.length := by
  have count (indices : List Nat) : (indices.flatMap (clampRow fresh sorted original)).length = 2 * indices.length := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.flatMap_cons, List.length_append, clampRow, List.length_cons, List.length_nil, ih, Nat.mul_succ]
      omega
  simp only [projectionGates, List.length_append, thresholdGates_length, count, List.length_range]

theorem projectionPins_length (fresh : Nat) (sorted original : List Nat) :
    (projectionPins fresh sorted original).length = original.length := by
  simp only [projectionPins, List.length_map, List.length_range]

theorem projectionPins_bounded (fresh : Nat) (sorted original : List Nat) :
    ∀ wire ∈ projectionPins fresh sorted original,
      fresh ≤ wire ∧ wire < fresh + (projectionGates fresh sorted original).length := by
  intro wire member
  obtain ⟨i, h, rfl⟩ := List.mem_map.mp member
  have index := List.mem_range.mp h
  simp only [projectionGates_length, clampStart, prefixWidth]
  omega

private theorem clampRow_valid (ports fresh : Nat) (sorted original : List Nat) (i : Nat) (hi : i < original.length)
    (prior : ∀ w ∈ original, w < fresh) :
    validGates ports (clampStart fresh sorted + 2 * i) (clampRow fresh sorted original i) = true := by
  have wire : original[i]?.getD 0 < fresh := by
    simp only [List.getElem?_eq_getElem hi, Option.getD_some]
    exact prior _ (List.getElem_mem hi)
  have start : fresh ≤ clampStart fresh sorted + 2 * i := by unfold clampStart; omega
  have threshold : thresholdPin fresh sorted.length < clampStart fresh sorted + 2 * i := by
    have t := thresholdPin_bound fresh sorted
    rw [← clampStart_eq] at t
    exact t.trans_le (Nat.le_add_right ..)
  simp only [clampRow, validGates, Gate.ready, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨wire.trans_le start, threshold⟩, ⟨⟨by omega, by omega⟩, True.intro⟩⟩

theorem projectionGates_valid (ports fresh : Nat) (sorted original : List Nat)
    (readySorted : ∀ w ∈ sorted, w < fresh) (readyOriginal : ∀ w ∈ original, w < fresh) :
    validGates ports fresh (projectionGates fresh sorted original) = true := by
  have rows := validGates_rangeBlocks (ports := ports) (base := clampStart fresh sorted) (stride := 2)
    (first := 0) (count := original.length) (blocks := clampRow fresh sorted original) (fun _ => rfl) (by
      intro i hi
      have within : i < original.length := by simpa only [Nat.zero_add] using (List.mem_range'_1.mp hi).2
      exact clampRow_valid ports fresh sorted original i within readyOriginal)
  rw [projectionGates, validGates_append, Bool.and_eq_true, ← clampStart_eq]
  exact ⟨thresholdGates_valid ports fresh sorted readySorted,
    by simpa only [Nat.mul_zero, Nat.add_zero, List.range_eq_range'] using rows⟩

private theorem clampRow_evaluated (ports values : Nat → Rat) (fresh : Nat) (sorted original : List Nat)
    (evaluated : Evaluated ports values fresh (projectionGates fresh sorted original)) :
    ∀ i < original.length, Evaluated ports values (clampStart fresh sorted + 2 * i) (clampRow fresh sorted original i) := by
  have after : Evaluated ports values (clampStart fresh sorted + 2 * 0)
      ((List.range' 0 original.length).flatMap (clampRow fresh sorted original)) := by
    have tail := evaluated.append.2
    rw [← clampStart_eq, List.range_eq_range'] at tail
    simpa only [Nat.mul_zero, Nat.add_zero] using tail
  intro i hi
  exact Evaluated.rangeBlocks (blocks := clampRow fresh sorted original) (stride := 2) (fun _ => rfl) after i
    (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using hi⟩)

/-- On an accepted trace, each output wire is the corresponding entry of
the threshold projection of the original scores. -/
theorem projectionGates_correct (ports values : Nat → Rat) (fresh : Nat) (sorted original : List Nat)
    (evaluated : Evaluated ports values fresh (projectionGates fresh sorted original)) (nonempty : sorted ≠ []) :
    (projectionPins fresh sorted original).map values = simplexProjection (sorted.map values) (original.map values) := by
  have threshold := thresholdGates_correct ports values fresh sorted evaluated.append.1 nonempty
  have zero : values fresh = Rational.zero.toRat := evaluated 0 (by simp [projectionGates, thresholdGates])
  have rows := clampRow_evaluated ports values fresh sorted original evaluated
  apply List.ext_getElem
  · simp only [projectionPins, simplexProjection, List.length_map, List.length_range]
  · intro i hi _
    have active : i < original.length := by simpa only [projectionPins, List.length_map, List.length_range] using hi
    have row := rows i active
    let start := clampStart fresh sorted + 2 * i
    have difference : values start = values original[i] - values (thresholdPin fresh sorted.length) := by
      simpa only [Nat.add_zero, clampRow, List.getElem_cons_zero, Gate.eval, List.getElem?_eq_getElem active,
        Option.getD_some] using row 0 (by simp [clampRow])
    have limit : values (start + 1) = max (values fresh) (values start) := row 1 (by simp [clampRow])
    simp only [projectionPins, List.getElem_map, List.getElem_range, simplexProjection]
    change values (start + 1) = _
    rw [limit, zero, Rational.toRat_zero, difference, threshold]

/-- Each multiplication in the projection uses the reciprocal literal
from the same prefix row. -/
theorem projectionGates_mul_literal (fresh : Nat) (sorted original : List Nat) {a b : Nat}
    (member : Gate.mul a b ∈ projectionGates fresh sorted original) :
    ∃ q : Rational, fresh ≤ b ∧ (projectionGates fresh sorted original)[b - fresh]? = some (.constant q) := by
  rcases List.mem_append.mp member with thresholds | clamps
  · have inRows : Gate.mul a b ∈ (List.range sorted.length).flatMap (prefixRow fresh sorted) := by
      simpa [thresholdGates] using thresholds
    obtain ⟨i, hi, occurs⟩ := List.mem_flatMap.mp inRows
    have index := List.mem_range.mp hi
    have address : b = prefixStart fresh i + 2 := by
      have eq : a = prefixStart fresh i + 1 ∧ b = prefixStart fresh i + 2 := by simpa [prefixRow] using occurs
      exact eq.2
    have within : b - fresh < (thresholdGates fresh sorted).length := by
      rw [thresholdGates_length, address]
      simp only [prefixStart, prefixWidth]
      omega
    have first : 2 ≤ b - fresh := by rw [address]; simp only [prefixStart, prefixWidth]; omega
    have addr : b - fresh - 2 = prefixWidth * i + 2 := by rw [address]; simp only [prefixStart, prefixWidth]; omega
    refine ⟨reciprocal i, by rw [address]; unfold prefixStart; omega, ?_⟩
    rw [projectionGates, List.getElem?_append_left within, thresholdGates,
      List.getElem?_append_right (show ([Gate.constant Rational.zero, Gate.constant Rational.one] : List Gate).length ≤
        b - fresh from first)]
    change (((List.range sorted.length).flatMap (prefixRow fresh sorted))[b - fresh - 2]?) = _
    rw [addr, List.range_eq_range', rangeBlocks_read (blocks := prefixRow fresh sorted) (stride := prefixWidth) (fun _ => rfl)
        0 sorted.length i 2 index (by decide), Nat.zero_add]
    rfl
  · obtain ⟨_, _, impossible⟩ := List.mem_flatMap.mp clamps
    simp [clampRow] at impossible

ptime_compile projectionGates

end TFNP.Polymatrix
