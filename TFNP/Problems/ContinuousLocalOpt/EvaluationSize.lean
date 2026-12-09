import TFNP.Problems.ContinuousLocalOpt
import TFNP.Problems.ContinuousLocalOpt.Totality

/-! # Encoded sizes of the exact continuous evaluation traces -/

namespace TFNP.ContinuousLocalOpt

open RationalCircuit (Circuit)

theorem rationalListLength_le (values : List Rational) (limit : Nat)
    (h : ∀ r ∈ values, r.encodedLength ≤ limit) :
    rationalListLength values ≤ values.length * (3 + limit) + 1 := by
  have helper (initial : Nat) :
      values.foldl (fun n r => n + (3 + r.encodedLength)) initial ≤
        initial + values.length * (3 + limit) := by
    induction values generalizing initial with
    | nil => simp
    | cons v vs ih =>
      have field := h v (List.mem_cons_self ..)
      have rest := ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) (initial + (3 + v.encodedLength))
      simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have result := helper 1
  simpa only [rationalListLength, Nat.add_comm] using result

private theorem primitiveValues_length (c : Circuit) (p : RationalPoint) :
    (c.primitiveValues p.coordinates).length ≤ c.gates.length + 3 := by
  have bound := List.length_filterMap_le RationalCircuit.Gate.constantValue c.gates
  simp only [Circuit.primitiveValues, RationalPoint.coordinates, List.length_append, List.length_cons,
    List.length_nil]
  omega

private theorem ready_of_member (ports start : Nat) (gates : List RationalCircuit.Gate)
    (valid : RationalCircuit.validGates ports start gates = true)
    (g : RationalCircuit.Gate) (member : g ∈ gates) : ∃ i, g.ready ports i = true := by
  induction gates generalizing start with
  | nil => simp at member
  | cons a rest ih =>
    simp only [RationalCircuit.validGates, Bool.and_eq_true] at valid
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨start, valid.1⟩
    · exact ih (start + 1) valid.2 later

theorem trace_entries_le (c : Circuit) (weights : List Nat) (p : RationalPoint) (n B : Nat)
    (nPos : 1 ≤ n) (bn : n ≤ B) (measured : c.measure ≤ n)
    (arity : c.inputs.length = 3) (valid : c.checkWeights weights = true) (cube : p.inCube = true)
    (width : ∀ q ∈ p.coordinates, q.encodedLength ≤ B) :
    ∀ i, (RationalCircuit.read (c.evaluate p.coordinates) i).encodedLength ≤ 100 * B * n^3 := by
  have w := (c.checkedWeights weights valid).2
  have cValid := valid
  simp only [Circuit.checkWeights, Bool.and_eq_true] at cValid
  have literals (q : Rational) (h : q ∈ c.gates.filterMap RationalCircuit.Gate.constantValue) :
      RationalCircuit.Gate.constant q ∈ c.gates := by
    obtain ⟨g, occurs, selected⟩ := List.mem_filterMap.mp h
    cases g <;> simp_all [RationalCircuit.Gate.constantValue]
  have allValid : ∀ q ∈ c.primitiveValues p.coordinates, q.valid = true := by
    intro q h
    rcases List.mem_append.mp h with fromPoint | fromCircuit
    · have units := cube
      simp only [RationalPoint.inCube, Bool.and_eq_true, inUnit_iff] at units
      have eq : q = p.x ∨ q = p.y ∨ q = p.z := by simpa [RationalPoint.coordinates] using fromPoint
      rcases eq with rfl | rfl | rfl
      · exact units.1.1.1
      · exact units.1.2.1
      · exact units.2.1
    · have h := cValid.1.1
      simp only [Circuit.valid, Bool.and_eq_true] at h
      obtain ⟨_, ready⟩ := ready_of_member c.inputs.length 0 c.gates h.1 _ (literals q fromCircuit)
      exact ready
  have sized : ∀ q ∈ c.primitiveValues p.coordinates, q.encodedLength ≤ B := by
    intro q h
    rcases List.mem_append.mp h with fromPoint | fromCircuit
    · exact width q fromPoint
    · exact ((c.literal_length_le q (literals q fromCircuit)).trans measured).trans bn
  have gLen : c.gates.length ≤ n := c.gates_length_le.trans measured
  have primitiveCount : (c.primitiveValues p.coordinates).length ≤ 4 * n :=
    (primitiveValues_length c p).trans (by omega)
  have cap : c.weightLimit ≤ 4 * n^2 := by
    have b : c.gates.length + 1 ≤ 2 * n := by omega
    calc
      c.weightLimit ≤ (2 * n) * (2 * n) := Nat.mul_le_mul b b
      _ = _ := by ring
  have primitiveProduct := Nat.mul_le_mul_left B primitiveCount
  have BPos : 1 ≤ B := nPos.trans bn
  have atLeast : 1 ≤ B * n^3 := Nat.mul_pos BPos (Nat.one_le_pow 3 n nPos)
  have totalWeight : B + c.gates.length + B * (c.primitiveValues p.coordinates).length ≤ 6 * B * n := by
    have bn' : B ≤ B * n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left B nPos
    rw [show B * (4 * n) = 4 * (B * n) by ring] at primitiveProduct
    rw [show 6 * B * n = 6 * (B * n) by ring]
    omega
  intro i
  by_cases h : i < c.gates.length
  · have inputLength : c.inputs.length = p.coordinates.length := arity
    have entries := c.arithmetic_size p.coordinates B c.weightLimit cValid.1.1 inputLength
      allValid sized w i h
    have first := Nat.mul_le_mul totalWeight cap
    have second := Nat.mul_le_mul primitiveProduct cap
    rw [show (6 * B * n) * (4 * n^2) = 24 * (B * n^3) by ring] at first
    rw [show (B * (4 * n)) * (4 * n^2) = 16 * (B * n^3) by ring] at second
    rw [show 100 * B * n^3 = 100 * (B * n^3) by ring]
    omega
  · have beyond : (c.evaluate p.coordinates).length ≤ i := by
      simpa only [Circuit.evaluate, RationalCircuit.evaluateGates_length] using Nat.le_of_not_gt h
    have z : Rational.zero.encodedLength = 6 := by
      unfold Rational.encodedLength
      simp [Rational.zero, Rational.bitCount]
    rw [show RationalCircuit.read (c.evaluate p.coordinates) i = Rational.zero by
      simp only [RationalCircuit.read, List.getElem?_eq_none beyond, Option.getD_none], z]
    rw [show 100 * B * n^3 = 100 * (B * n^3) by ring]
    omega

theorem trace_length_le (c : Circuit) (weights : List Nat) (p : RationalPoint) (n B : Nat)
    (nPos : 1 ≤ n) (bn : n ≤ B) (measured : c.measure ≤ n)
    (arity : c.inputs.length = 3) (valid : c.checkWeights weights = true) (cube : p.inCube = true)
    (width : ∀ q ∈ p.coordinates, q.encodedLength ≤ B) :
    rationalListLength (c.evaluate p.coordinates) ≤ 104 * B * n^4 := by
  have field (r : Rational) (h : r ∈ c.evaluate p.coordinates) : r.encodedLength ≤ 100 * B * n^3 := by
    obtain ⟨i, eq⟩ := List.getElem?_of_mem h
    have size := trace_entries_le c weights p n B nPos bn measured arity valid cube width i
    simpa only [RationalCircuit.read, eq, Option.getD_some] using size
  have total := rationalListLength_le _ _ field
  have hn := c.gates_length_le.trans measured
  have scale := Nat.mul_le_mul_right (3 + 100 * B * n^3) hn
  simp only [Circuit.evaluate, RationalCircuit.evaluateGates_length] at total
  have n4 := Nat.pow_le_pow_right (show 0 < n from nPos) (show 1 ≤ 4 by decide)
  have nB : n ≤ B * n^4 := by
    simpa only [Nat.pow_one, Nat.one_mul] using Nat.mul_le_mul (nPos.trans bn) n4
  have one : 1 ≤ B * n^4 := nPos.trans nB
  have combined := total.trans (Nat.add_le_add_right scale 1)
  rw [show n * (3 + 100 * B * n^3) + 1 = 3 * n + 100 * (B * n^4) + 1 by ring] at combined
  rw [show 104 * B * n^4 = 104 * (B * n^4) by ring]
  exact combined.trans (by omega)

end TFNP.ContinuousLocalOpt
