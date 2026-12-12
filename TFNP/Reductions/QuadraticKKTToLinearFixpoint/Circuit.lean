import TFNP.Problems.QuadraticKKT.Semantics
import TFNP.Problems.LinearFixpoint.Weights

/-! # An affine circuit for subtracting the gradient of a quadratic -/

namespace TFNP.QuadraticKKT

open RationalCircuit

private def coordinateTerms (i : Nat) (ts : List Monomial) : List (Nat × Rational) :=
  ts.flatMap fun t =>
    [(t.right, if t.left == i then t.coefficient else Rational.zero),
     (t.left, if t.right == i then t.coefficient else Rational.zero)]

private def subtractTerm (fresh : Nat) (t : Nat × Rational) : List Gate :=
  [.constant t.2, .mul t.1 fresh, .sub (fresh - 1) (fresh + 1)]

private def subtractTerms (fresh : Nat) : List (Nat × Rational) → List Gate
  | [] => []
  | t :: ts => subtractTerm fresh t ++ subtractTerms (fresh + 3) ts

private theorem subtractTerms_length (fresh : Nat) (ts : List (Nat × Rational)) :
    (subtractTerms fresh ts).length = 3 * ts.length := by
  induction ts generalizing fresh with
  | nil => rfl
  | cons t ts ih =>
    simp only [subtractTerms, subtractTerm, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private def rowWidth (g : Instance) : Nat := 2 + 6 * g.quadratic.length

private def gradientRow (g : Instance) (i : Nat) : List Gate :=
  let fresh := g.linear.length + rowWidth g * i
  [.constant (read g.linear i), .sub i fresh] ++
    subtractTerms (fresh + 2) (coordinateTerms i g.quadratic)

private theorem coordinateTerms_length (i : Nat) (ts : List Monomial) :
    (coordinateTerms i ts).length = 2 * ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [coordinateTerms, Nat.mul_succ]
    omega

private theorem gradientRow_length (g : Instance) (i : Nat) :
    (gradientRow g i).length = rowWidth g := by
  simp only [gradientRow, List.length_append, List.length_cons, List.length_nil, subtractTerms_length,
    coordinateTerms_length, rowWidth]
  omega

/-- The output clipping in LinearFixpoint supplies the projection onto the
unit box. The gates here only compute the affine part of that update. -/
def descentCircuit (g : Instance) : Circuit :=
  let n := g.linear.length
  let indices := List.range' 0 n
  ⟨List.replicate n (),
    indices.map Gate.input ++ indices.flatMap (gradientRow g),
    indices.map fun i => n + rowWidth g * (i + 1) - 1⟩

theorem descentCircuit_inputCount (g : Instance) :
    (descentCircuit g).inputs.length = g.linear.length := by
  simp [descentCircuit]

theorem descentCircuit_outputCount (g : Instance) :
    (descentCircuit g).outputs.length = g.linear.length := by
  simp [descentCircuit]

private theorem inputGates_valid (count fresh : Nat) (xs : List Nat)
    (ready : ∀ i ∈ xs, i < count) : validGates count fresh (xs.map Gate.input) = true := by
  induction xs generalizing fresh with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons, validGates, Gate.ready, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ready i List.mem_cons_self, ih _ (fun j hj => ready j (List.mem_cons_of_mem _ hj))⟩

private theorem terms_valid {g : Instance} (h : g.valid = true) (i : Nat) :
    ∀ t ∈ coordinateTerms i g.quadratic, t.1 < g.linear.length ∧ t.2.valid = true := by
  intro t ht
  obtain ⟨m, member, atTerm⟩ := List.mem_flatMap.mp ht
  have terms := h
  simp only [Instance.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at terms
  have good := terms.2 m member
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at atTerm
  rcases atTerm with rfl | rfl
  · exact ⟨good.1.2, by split; exact good.2; exact (by simp [Rational.valid_iff, Rational.zero] : Rational.zero.valid = true)⟩
  · exact ⟨good.1.1, by split; exact good.2; exact (by simp [Rational.valid_iff, Rational.zero] : Rational.zero.valid = true)⟩

private theorem subtractTerm_ready {t : Nat × Rational} {ports fresh : Nat}
    (wire : t.1 < fresh) (coef : t.2.valid = true) (positive : 0 < fresh) :
    validGates ports fresh (subtractTerm fresh t) = true := by
  simp [subtractTerm, validGates, Gate.ready, coef, show t.1 < fresh + 1 by omega,
    show fresh < fresh + 1 by omega, show fresh - 1 < fresh + 1 + 1 by omega,
    show fresh + 1 < fresh + 1 + 1 by omega]

private theorem subtractTerms_ready {count ports fresh : Nat} (ts : List (Nat × Rational))
    (earlier : count ≤ fresh) (positive : 0 < fresh)
    (ready : ∀ t ∈ ts, t.1 < count ∧ t.2.valid = true) :
    validGates ports fresh (subtractTerms fresh ts) = true := by
  induction ts generalizing fresh with
  | nil => rfl
  | cons t ts ih =>
    rw [subtractTerms, validGates_append, Bool.and_eq_true]
    have head := ready t List.mem_cons_self
    exact ⟨subtractTerm_ready (head.1.trans_le earlier) head.2 positive,
      ih (by simp [subtractTerm]; omega) (by simp [subtractTerm])
        (fun q h => ready q (List.mem_cons_of_mem _ h))⟩

private theorem subtractTerms_linear (fresh : Nat) (ts : List (Nat × Rational)) :
    LinearBlock fresh (subtractTerms fresh ts) := by
  induction ts generalizing fresh with
  | nil => intro a b h; simp [subtractTerms] at h
  | cons t ts ih =>
    have here : LinearBlock fresh (subtractTerm fresh t) := by
      intro a b h
      simp only [subtractTerm, List.mem_cons, List.mem_nil_iff, or_false,
        Gate.mul.injEq, reduceCtorEq, false_or, or_false] at h
      rcases h with ⟨rfl, rfl⟩
      exact Or.inr ⟨t.2, le_rfl, by simp [subtractTerm]⟩
    exact here.append (ih (fresh+3))

private theorem gradientRow_ready (g : Instance) (h : g.valid = true) {i : Nat}
    (hi : i < g.linear.length) :
    validGates g.linear.length (g.linear.length + rowWidth g * i) (gradientRow g i) = true := by
  let fresh := g.linear.length + rowWidth g * i
  have old : g.linear.length ≤ fresh := Nat.le_add_right ..
  have coef : (read g.linear i).valid = true := by
    have fields := h
    simp only [Instance.valid, Bool.and_eq_true] at fields
    have member := List.getElem_mem (l := g.linear) hi
    simpa only [RationalCircuit.read, List.getElem?_eq_getElem hi, Option.getD_some] using
      (List.all_eq_true.mp fields.1 _ member)
  have rest := subtractTerms_ready (ports := g.linear.length) (fresh := fresh + 2)
    (coordinateTerms i g.quadratic) (by omega) (by omega) (terms_valid h i)
  change validGates g.linear.length fresh
    ([.constant (read g.linear i), .sub i fresh] ++ subtractTerms (fresh+2) (coordinateTerms i g.quadratic)) = true
  rw [validGates_append]
  simp only [validGates, Gate.ready, List.length_cons, List.length_nil,
    coef, rest, Bool.and_eq_true, decide_eq_true_eq, true_and, and_true]
  omega

private theorem gradientRow_linear (g : Instance) (i : Nat) :
    LinearBlock (g.linear.length + rowWidth g * i) (gradientRow g i) := by
  let fresh := g.linear.length + rowWidth g * i
  have head : LinearBlock fresh [.constant (read g.linear i), .sub i fresh] := by
    intro a b h
    simp at h
  exact head.append (subtractTerms_linear (fresh+2) (coordinateTerms i g.quadratic))

private theorem blockCount {blocks : Nat → List Gate} {stride : Nat}
    (width : ∀ i, (blocks i).length = stride) (first count : Nat) :
    ((List.range' first count).flatMap blocks).length = stride * count := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih =>
    simp [List.range'_succ, width, ih, Nat.mul_succ, Nat.add_comm]

theorem descentCircuit_gateCount (g : Instance) :
    (descentCircuit g).gates.length = g.linear.length + rowWidth g * g.linear.length := by
  simp only [descentCircuit, List.length_append, List.length_map, List.length_range',
    blockCount (gradientRow_length g)]

theorem descentCircuit_valid (g : Instance) (h : g.valid = true) :
    (descentCircuit g).valid = true := by
  let n := g.linear.length
  let indices := List.range' 0 n
  have inRange (i : Nat) (hi : i ∈ indices) : i < n := by
    simpa [indices, List.mem_range'] using hi
  have inputs := inputGates_valid n 0 indices inRange
  have rows := validGates_rangeBlocks (first := 0) (count := n) (base := n) (gradientRow_length g)
    (by
      intro i hi
      exact gradientRow_ready g h (inRange i hi))
  have start : 0 + (indices.map Gate.input).length = n := by simp [indices]
  rw [Circuit.valid, Bool.and_eq_true]
  constructor
  · rw [descentCircuit_inputCount]
    change validGates n 0 (indices.map Gate.input ++ indices.flatMap (gradientRow g)) = true
    rw [validGates_append, start, inputs]
    simpa using rows
  · rw [List.all_eq_true]
    intro out member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    rw [decide_eq_true_eq, descentCircuit_gateCount]
    have width : i+1 ≤ g.linear.length := Nat.succ_le_of_lt (inRange i hi)
    have within := Nat.mul_le_mul_left (rowWidth g) width
    have positive : 0 < g.linear.length := (Nat.zero_le i).trans_lt (inRange i hi)
    omega

theorem descentCircuit_linear (g : Instance) : LinearBlock 0 (descentCircuit g).gates := by
  let n := g.linear.length
  let indices := List.range' 0 n
  have inputs : LinearBlock 0 (indices.map Gate.input) := by
    intro a b member
    obtain ⟨i, _, equality⟩ := List.mem_map.mp member
    cases equality
  have rows := LinearBlock.rangeBlocks (first := 0) (count := n) (base := n) (gradientRow_length g)
    (fun i _ => gradientRow_linear g i)
  have start : 0 + (indices.map Gate.input).length = n + rowWidth g * 0 := by simp [indices]
  exact inputs.append (start.symm ▸ rows)

def build (g : Instance) : LinearFixpoint.Instance :=
  let circuit := descentCircuit g
  ⟨circuit, LinearFixpoint.computeLinearWeights circuit⟩

theorem build_valid (g : Instance) (h : g.valid = true) : (build g).valid = true := by
  have valid := descentCircuit_valid g h
  have linear := LinearFixpoint.linearGates_of_block _ (descentCircuit_linear g)
  have square := (descentCircuit_inputCount g).trans (descentCircuit_outputCount g).symm
  change (LinearFixpoint.Instance.mk (descentCircuit g) (LinearFixpoint.computeLinearWeights (descentCircuit g))).valid = true
  rw [LinearFixpoint.computeLinearWeights_eq _ valid linear]
  exact LinearFixpoint.valid_evaluatedWeights _ valid square linear

private theorem subtractTerms_evaluated {ports values : Nat → Rat} {fresh : Nat}
    (ts : List (Nat × Rational)) (h : Evaluated ports values fresh (subtractTerms fresh ts)) :
    values (fresh + 3 * ts.length - 1) =
      values (fresh - 1) - (ts.map fun t => values t.1 * t.2.toRat).sum := by
  induction ts generalizing fresh with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨head, rest⟩ := h.append
    have coef : values fresh = t.2.toRat := by
      simpa [subtractTerm, Gate.eval] using head 0 (by simp [subtractTerm])
    have product : values (fresh+1) = values t.1 * t.2.toRat := by
      simpa [subtractTerm, Gate.eval, coef] using head 1 (by simp [subtractTerm])
    have difference : values (fresh+2) = values (fresh-1) - values t.1 * t.2.toRat := by
      simpa [subtractTerm, Gate.eval, product] using head 2 (by simp [subtractTerm])
    have tail := ih (fresh := fresh+3) rest
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    rw [show fresh + (3 * ts.length + 3) - 1 = fresh + 3 + 3 * ts.length - 1 by omega, tail,
      show fresh + 3 - 1 = fresh + 2 by omega, difference]
    ring

private theorem coordinateTerms_sum (i : Nat) (ts : List Monomial) (values : Nat → Rat) :
    ((coordinateTerms i ts).map fun t => values t.1 * t.2.toRat).sum =
      (ts.map fun t => t.slope values i).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [coordinateTerms, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.sum_cons]
    change values t.right * (if t.left == i then t.coefficient else Rational.zero).toRat +
      (values t.left * (if t.right == i then t.coefficient else Rational.zero).toRat +
        ((coordinateTerms i ts).map fun t => values t.1 * t.2.toRat).sum) = _
    rw [ih]
    by_cases hleft : t.left = i <;> by_cases hright : t.right = i <;>
      simp only [beq_iff_eq, hleft, hright, Monomial.slope, ite_true, ite_false, Rational.toRat_zero,
        mul_zero, zero_add, add_zero] <;> ring

private theorem gradientRow_evaluated (g : Instance) (i : Nat) {ports values : Nat → Rat}
    (h : Evaluated ports values (g.linear.length + rowWidth g * i) (gradientRow g i)) :
    values (g.linear.length + rowWidth g * (i + 1) - 1) = values i - g.gradient values i := by
  let fresh := g.linear.length + rowWidth g * i
  have ⟨first, rest⟩ := h.append
  have coef : values fresh = (read g.linear i).toRat := by
    simpa [fresh, Gate.eval] using first 0 (by simp)
  have initial : values (fresh+1) = values i - (read g.linear i).toRat := by
    simpa [Gate.eval, coef, fresh] using first 1 (by simp)
  have later := subtractTerms_evaluated (coordinateTerms i g.quadratic) rest
  change values (fresh + 2 + 3 * (coordinateTerms i g.quadratic).length - 1) =
    values (fresh + 2 - 1) - _ at later
  rw [coordinateTerms_length, coordinateTerms_sum] at later
  have endAt : fresh + 2 + 3 * (2 * g.quadratic.length) - 1 =
      g.linear.length + rowWidth g * (i + 1) - 1 := by
    simp only [fresh, Nat.mul_succ, rowWidth]
    omega
  rw [endAt, show fresh + 2 - 1 = fresh + 1 by omega, initial] at later
  rw [later, Instance.gradient]
  ring

theorem descentCircuit_evaluated (g : Instance) (good : g.valid = true) {ports values : Nat → Rat}
    (h : Evaluated ports values 0 (descentCircuit g).gates) {i : Nat} (hi : i < g.linear.length) :
    values ((descentCircuit g).outputs[i]?.getD 0) = ports i - g.gradient ports i := by
  let n := g.linear.length
  let indices := List.range' 0 n
  change Evaluated ports values 0 (indices.map Gate.input ++ indices.flatMap (gradientRow g)) at h
  obtain ⟨inputs, rows⟩ := h.append
  have start : 0 + (indices.map Gate.input).length = n + rowWidth g * 0 := by simp [indices]
  rw [start] at rows
  have member : i ∈ indices := by simpa [indices, List.mem_range'] using hi
  have row := rows.rangeBlocks (gradientRow_length g) i member
  have onInput (j : Nat) (hj : j < n) : values j = ports j := by
    have index : j < (indices.map Gate.input).length := by simpa [indices] using hj
    simpa [indices, Gate.eval] using inputs j index
  have out : (descentCircuit g).outputs[i]?.getD 0 = n + rowWidth g * (i+1) - 1 := by
    simp [descentCircuit, hi, n]
  rw [out, gradientRow_evaluated g i row, onInput i hi]
  congr 1
  unfold Instance.gradient
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have fields : t.left < n ∧ t.right < n := by
    simp only [Instance.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at good
    exact (good.2 t ht).1
  simp only [Monomial.slope, onInput t.left fields.1, onInput t.right fields.2]

private theorem list_length_le {α : Type} (size : α → Nat) (xs : List α) :
    xs.length ≤ listEncodingSize size xs := by
  induction xs with
  | nil => simp [listEncodingSize]
  | cons x xs ih => simp only [List.length_cons, listEncodingSize]; omega

private theorem item_size_le {α : Type} (size : α → Nat) {xs : List α} {x : α} (h : x ∈ xs) :
    size x ≤ listEncodingSize size xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    simp only [listEncodingSize]
    rcases h with rfl | h
    · omega
    · have smaller := ih h
      omega

private theorem const_in_subtractTerms {q : Rational} (fresh : Nat) (ts : List (Nat × Rational))
    (h : Gate.constant q ∈ subtractTerms fresh ts) : ∃ t ∈ ts, q = t.2 := by
  induction ts generalizing fresh with
  | nil => simp [subtractTerms] at h
  | cons t ts ih =>
    rcases List.mem_append.mp h with head | rest
    · simp [subtractTerm] at head
      exact ⟨t, List.mem_cons_self, head⟩
    · obtain ⟨item, occurs, same⟩ := ih _ rest
      exact ⟨item, List.mem_cons_of_mem _ occurs, same⟩

private theorem const_in_coordinateTerms (i : Nat) (ts : List Monomial) {t : Nat × Rational}
    (h : t ∈ coordinateTerms i ts) : t.2 = Rational.zero ∨ ∃ term ∈ ts, t.2 = term.coefficient := by
  obtain ⟨m, present, whereTerm⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at whereTerm
  rcases whereTerm with rfl | rfl
  · split <;> first | exact Or.inl rfl | exact Or.inr ⟨m, present, rfl⟩
  · split <;> first | exact Or.inl rfl | exact Or.inr ⟨m, present, rfl⟩

private theorem descentCircuit_const_le (g : Instance) {q : Rational} (h : Gate.constant q ∈ (descentCircuit g).gates) :
    q.encodedLength ≤ 2 * (g.encodedLength + 1) := by
  rcases List.mem_append.mp h with inputs | rows
  · obtain ⟨_, _, same⟩ := List.mem_map.mp inputs
    cases same
  obtain ⟨i, _, row⟩ := List.mem_flatMap.mp rows
  rcases List.mem_append.mp row with linear | quadratic
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, Gate.constant.injEq, reduceCtorEq] at linear
    subst q
    cases entry : g.linear[i]? with
    | none =>
      have minSize : 1 ≤ pointSize g.linear := listEncodingSize_pos _ _
      have minTerms := listEncodingSize_pos Monomial.encodedLength g.quadratic
      change (read g.linear i).encodedLength ≤ _
      rw [RationalCircuit.read, entry, Option.getD_none]
      have zeroLen : Rational.zero.encodedLength = 6 := by
        simp [Rational.encodedLength, Rational.zero, Rational.bitCount]
      rw [zeroLen, Instance.encodedLength]
      omega
    | some coefficient =>
      have size := item_size_le Rational.encodedLength (List.mem_of_getElem? entry)
      change (read g.linear i).encodedLength ≤ _
      rw [RationalCircuit.read, entry, Option.getD_some, Instance.encodedLength]
      change coefficient.encodedLength ≤ listEncodingSize Rational.encodedLength g.linear at size
      unfold pointSize
      omega
  · obtain ⟨term, present, equal⟩ := const_in_subtractTerms _ _ quadratic
    rcases const_in_coordinateTerms i g.quadratic present with zero | ⟨m, hm, coefficient⟩
    · have minSize : 1 ≤ pointSize g.linear := listEncodingSize_pos _ _
      have minTerms := listEncodingSize_pos Monomial.encodedLength g.quadratic
      rw [equal, zero, show Rational.zero.encodedLength = 6 by
        simp [Rational.encodedLength, Rational.zero, Rational.bitCount], Instance.encodedLength]
      omega
    · have width := item_size_le Monomial.encodedLength hm
      rw [equal, coefficient, Instance.encodedLength]
      change 3 + 2 * Rational.bitCount m.left + 2 * Rational.bitCount m.right +
        m.coefficient.encodedLength ≤ listEncodingSize Monomial.encodedLength g.quadratic at width
      omega

theorem build_size (g : Instance) : (build g).sizeMeasure ≤ 10 * (g.encodedLength + 1)^4 := by
  let n := g.encodedLength + 1
  have minLinear : 1 ≤ pointSize g.linear := listEncodingSize_pos _ _
  have minTerms := listEncodingSize_pos Monomial.encodedLength g.quadratic
  have n4 : 4 ≤ n := by simp only [n, Instance.encodedLength]; omega
  have positive : 0 < n := by omega
  have dim := list_length_le Rational.encodedLength g.linear
  change g.linear.length ≤ pointSize g.linear at dim
  have terms := list_length_le Monomial.encodedLength g.quadratic
  have dimBound : g.linear.length + 1 ≤ n := by simp only [n, Instance.encodedLength]; omega
  have termBound : g.quadratic.length ≤ n := by simp only [n, Instance.encodedLength]; omega
  have rowBound : rowWidth g ≤ 8*n := by unfold rowWidth; omega
  have gates : (descentCircuit g).gates.length ≤ 9*n^2 := by
    rw [descentCircuit_gateCount]
    have mul := Nat.mul_le_mul rowBound (show g.linear.length ≤ n by omega)
    calc
      _ ≤ n + (8*n)*n := by omega
      _ ≤ n^2 + (8*n)*n := Nat.add_le_add_right (Nat.le_self_pow (by decide) _) _
      _ = _ := by ring
  have measure := (descentCircuit g).measure_le_of_literal_bound (2*n)
    (fun _ h => descentCircuit_const_le g h)
  have measureBound : (descentCircuit g).measure ≤ 27*n^3 := by
    calc
      _ ≤ (descentCircuit g).gates.length * (1 + 2*n) := measure
      _ ≤ (9*n^2)*(3*n) := Nat.mul_le_mul gates (by omega)
      _ = _ := by ring
  change (descentCircuit g).measure + (descentCircuit g).inputs.length + 1 ≤ 10*n^4
  rw [descentCircuit_inputCount]
  have nCubed : n ≤ n^3 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ 28*n^3 := by omega
    _ ≤ (10*n)*n^3 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem build_cutoff (g : Instance) : (build g).cutoff ≤ g.cutoff := by
  rw [LinearFixpoint.Instance.cutoff_eq, g.cutoff_eq, ← g.encodedLength_eq]
  calc
    _ ≤ 10000 * (10*(g.encodedLength + 1)^4)^8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (build_size g) 8)
    _ = answerBound.eval g.encodedLength := by unfold answerBound PTime.TM.PolynomialBound.eval; ring

end TFNP.QuadraticKKT
