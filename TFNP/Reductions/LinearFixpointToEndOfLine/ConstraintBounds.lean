import TFNP.Reductions.LinearFixpointToEndOfLine.DenseRows
import TFNP.Data.Circuit.RationalTrace.Weight
import TFNP.Data.Circuit.RationalTrace.Measure

/-!
# Width and address bounds for sparse fixed-point constraints

Each gate contributes a form with at most two terms. Its coefficients are
fixed constants or literals from the original circuit. Adding the equation
for the gate wire gives a row with at most three terms.
-/

namespace TFNP.RationalCircuit

def Variable.InCircuit (c : Circuit) : Variable → Prop
  | .port i => i < c.inputs.length
  | .wire i => i < c.gates.length

def Circuit.BoundedLiteral (c : Circuit) (q : Rational) : Prop :=
  q.valid = true ∧ q.encodedLength ≤ c.measure + 8

private theorem zeroBound (c : Circuit) : c.BoundedLiteral Rational.zero := by
  refine ⟨by simp [Rational.valid_iff, Rational.zero], ?_⟩
  have length : Rational.zero.encodedLength ≤ 8 := by simp [Rational.encodedLength, Rational.zero, Rational.bitCount]
  exact length.trans (Nat.le_add_left ..)

private theorem oneBound (c : Circuit) : c.BoundedLiteral Rational.one := by
  refine ⟨by simp [Rational.valid_iff, Rational.one], ?_⟩
  have length : Rational.one.encodedLength ≤ 8 := by simp [Rational.encodedLength, Rational.one, Rational.bitCount]
  exact length.trans (Nat.le_add_left ..)

theorem Circuit.BoundedLiteral.negate {c : Circuit} {q : Rational} (bounded : c.BoundedLiteral q) :
    c.BoundedLiteral q.negate := by
  refine ⟨?_, ?_⟩
  · simpa only [Rational.valid_iff, Rational.negate, Int.natAbs_neg] using bounded.1
  · simpa only [Rational.encodedLength, Rational.negate, Int.natAbs_neg] using bounded.2

structure AffineForm.Bounded (c : Circuit) (f : AffineForm) : Prop where
  count : f.terms.length ≤ 2
  constant : c.BoundedLiteral f.constant
  terms : ∀ term ∈ f.terms, c.BoundedLiteral term.1 ∧ term.2.InCircuit c

structure GateRegion.Bounded (c : Circuit) (r : GateRegion) : Prop where
  form : r.form.Bounded c
  order : ∀ a b, r.ordering = some (a, b) → a < c.gates.length ∧ b < c.gates.length

private theorem gateLiteralBound (c : Circuit) (syntaxOk : validGates c.inputs.length 0 c.gates = true)
    (i : Nat) {q : Rational} (stored : coefficientAt c.gates i = some q) : c.BoundedLiteral q := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp (coefficientAt_eq_some.mp stored)
  have ready := validGates_ready_at c.inputs.length 0 c.gates syntaxOk inside
  have length := c.literal_length_le q (value ▸ List.getElem_mem inside)
  exact ⟨by simpa only [value, Gate.ready] using ready, length.trans (Nat.le_add_right ..)⟩

theorem Circuit.gateRegion_bounded (c : Circuit) (valid : c.valid = true) (i : Nat) (hi : i < c.gates.length)
    (takeLeft : Bool) : (c.gates[i].region c.gates takeLeft).Bounded c := by
  have good := valid
  simp only [Circuit.valid, Bool.and_eq_true] at good
  have ready := validGates_ready_at c.inputs.length 0 c.gates good.1 hi
  rw [Nat.zero_add] at ready
  have single (q : Rational) (v : Variable) (constant : c.BoundedLiteral q) (variableOK : v.InCircuit c) :
      (⟨Rational.zero, [(q, v)]⟩ : AffineForm).Bounded c := by
    refine ⟨by simp, zeroBound c, ?_⟩
    intro term h
    have eq : term = (q, v) := by simpa using h
    subst term
    exact ⟨constant, variableOK⟩
  have pair (q : Rational) (a b : Nat) (constant : c.BoundedLiteral q)
      (wires : a < i ∧ b < i) :
      (⟨Rational.zero, [(Rational.one, .wire a), (q, .wire b)]⟩ : AffineForm).Bounded c := by
    refine ⟨by simp, zeroBound c, ?_⟩
    intro term present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact ⟨oneBound c, wires.1.trans hi⟩
    · exact ⟨constant, wires.2.trans hi⟩
  have withoutOrder (form : AffineForm) (h : form.Bounded c) : (⟨form, none⟩ : GateRegion).Bounded c := by
    exact ⟨h, by intro a b impossible; cases impossible⟩
  have withOrder (formula order : Nat) (hf : formula < c.gates.length) (ho : order < c.gates.length)
      (first : Bool) :
      (⟨⟨Rational.zero, [(Rational.one, .wire formula)]⟩,
        some (if first then (formula, order) else (order, formula))⟩ : GateRegion).Bounded c := by
    refine ⟨single _ _ (oneBound c) hf, ?_⟩
    intro a b h
    cases first
    · change some (order, formula) = some (a, b) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1 ▸ ho, h.2 ▸ hf⟩
    · change some (formula, order) = some (a, b) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1 ▸ hf, h.2 ▸ ho⟩
  cases eq : c.gates[i] with
  | input p =>
    have earlier : p < c.inputs.length := by simpa only [eq, Gate.ready, decide_eq_true_eq] using ready
    exact withoutOrder _ (single _ _ (oneBound c) earlier)
  | constant q =>
    have lit := gateLiteralBound c good.1 i (coefficientAt_eq_some.mpr (by
      rw [List.getElem?_eq_getElem hi, eq]))
    exact withoutOrder _ ⟨by simp, lit, by simp⟩
  | add a b =>
    have wires : a < i ∧ b < i := by simpa only [eq, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
    exact withoutOrder _ (pair _ a b (oneBound c) wires)
  | sub a b =>
    have wires : a < i ∧ b < i := by simpa only [eq, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
    exact withoutOrder _ (pair _ a b (oneBound c).negate wires)
  | mul a b =>
    have wires : a < i ∧ b < i := by simpa only [eq, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
    simp only [Gate.region]
    split
    · rename_i q stored
      exact withoutOrder _ (single _ _ (gateLiteralBound c good.1 a stored) (wires.2.trans hi))
    · split
      · rename_i q stored
        exact withoutOrder _ (single _ _ (gateLiteralBound c good.1 b stored) (wires.1.trans hi))
      · exact withoutOrder _ ⟨by simp, zeroBound c, by simp⟩
  | min a b =>
    have wires : a < i ∧ b < i := by simpa only [eq, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
    cases takeLeft
    · exact withOrder b a (wires.2.trans hi) (wires.1.trans hi) true
    · exact withOrder a b (wires.1.trans hi) (wires.2.trans hi) true
  | max a b =>
    have wires : a < i ∧ b < i := by simpa only [eq, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready
    cases takeLeft
    · exact withOrder b a (wires.2.trans hi) (wires.1.trans hi) false
    · exact withOrder a b (wires.1.trans hi) (wires.2.trans hi) false


/-- All stored fields of a generated sparse row are bounded, and all its
variables belong to the circuit's column list. -/
structure Constraint.Bounded (c : Circuit) (row : Constraint) : Prop where
  count : row.terms.length ≤ 3
  rhs : c.BoundedLiteral row.rhs
  terms : ∀ term ∈ row.terms, c.BoundedLiteral term.1 ∧ term.2.InCircuit c

private theorem Constraint.affineEquality_bounded (c : Circuit) (v : Variable) (f : AffineForm)
    (variableOK : v.InCircuit c) (bounded : f.Bounded c) : (Constraint.affineEquality v f).Bounded c := by
  have count := bounded.count
  refine ⟨?_, bounded.constant, ?_⟩
  · simp only [Constraint.affineEquality, List.length_cons, List.length_map]
    omega
  · intro term member
    change term ∈ (Rational.one, v) :: f.terms.map (fun (q, w) => (q.negate, w)) at member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨oneBound c, variableOK⟩
    · obtain ⟨⟨q, w⟩, inTerms, rfl⟩ := List.mem_map.mp tail
      have facts := bounded.terms (q, w) inTerms
      exact ⟨facts.1.negate, facts.2⟩

private theorem Constraint.upperBound_bounded (c : Circuit) (v : Variable) (q : Rational)
    (variableOK : v.InCircuit c) (bound : c.BoundedLiteral q) : (Constraint.upperBound v q).Bounded c := by
  refine ⟨by simp [Constraint.upperBound], bound, ?_⟩
  intro term h
  have eq : term = (Rational.one, v) := by simpa [Constraint.upperBound] using h
  subst term
  exact ⟨oneBound c, variableOK⟩

private theorem Constraint.lowerBound_bounded (c : Circuit) (v : Variable) (q : Rational)
    (variableOK : v.InCircuit c) (bound : c.BoundedLiteral q) : (Constraint.lowerBound v q).Bounded c := by
  refine ⟨by simp [Constraint.lowerBound], bound.negate, ?_⟩
  intro term h
  have eq : term = (Rational.one.negate, v) := by simpa [Constraint.lowerBound] using h
  subst term
  exact ⟨(oneBound c).negate, variableOK⟩

private theorem Constraint.compareVariables_bounded (c : Circuit) (a b : Variable)
    (left : a.InCircuit c) (right : b.InCircuit c) : (Constraint.compareVariables a b).Bounded c := by
  refine ⟨by simp [Constraint.compareVariables], zeroBound c, ?_⟩
  intro term h
  simp only [Constraint.compareVariables, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨oneBound c, left⟩
  · exact ⟨(oneBound c).negate, right⟩

private theorem GateRegion.constraints_bounded (c : Circuit) (gate : GateRegion) (i : Nat)
    (wire : i < c.gates.length) (region : gate.Bounded c) :
    ∀ row ∈ gate.constraints i, row.Bounded c := by
  intro row member
  change row ∈ _ :: _ at member
  rcases List.mem_cons.mp member with head | tail
  · subst row
    exact Constraint.affineEquality_bounded c _ _ wire region.form
  · obtain ⟨⟨a, b⟩, index, rfl⟩ := List.mem_map.mp tail
    have same : gate.ordering = some (a,b) := by simpa using index
    obtain ⟨ha,hb⟩ := region.order a b same
    exact Constraint.compareVariables_bounded c _ _ ha hb

private theorem ClampBranch.form_bounded (c : Circuit) (branch : ClampBranch) (wire : Nat) (hi : wire < c.gates.length) :
    (branch.form wire).Bounded c := by
  cases branch with
  | lower => exact ⟨by simp [ClampBranch.form], zeroBound c, by simp [ClampBranch.form]⟩
  | upper => exact ⟨by simp [ClampBranch.form], oneBound c, by simp [ClampBranch.form]⟩
  | interior =>
    change (⟨Rational.zero, [(Rational.one, .wire wire)]⟩ : AffineForm).Bounded c
    refine ⟨by simp, zeroBound c, ?_⟩
    intro entry h
    have eq : entry = (Rational.one, .wire wire) := by simpa using h
    subst entry
    exact ⟨oneBound c, hi⟩

private theorem ClampBranch.constraints_bounded (c : Circuit) (i w : Nat) (input : i < c.inputs.length)
    (wire : w < c.gates.length) (branch : ClampBranch) : ∀ row ∈ branch.constraints i w, row.Bounded c := by
  intro row member
  change row ∈ _ :: _ at member
  rcases List.mem_cons.mp member with head | tail
  · subst row
    exact Constraint.affineEquality_bounded c _ _ input (branch.form_bounded c w wire)
  · cases branch with
    | lower =>
      have same : row = Constraint.upperBound (.wire w) Rational.zero := by simpa [ClampBranch.inequalities] using tail
      subst row
      exact Constraint.upperBound_bounded c _ _ wire (zeroBound c)
    | upper =>
      have same : row = Constraint.lowerBound (.wire w) Rational.one := by simpa [ClampBranch.inequalities] using tail
      subst row
      exact Constraint.lowerBound_bounded c _ _ wire (oneBound c)
    | interior =>
      simp only [ClampBranch.inequalities, List.mem_cons, List.not_mem_nil, or_false] at tail
      rcases tail with rfl | rfl
      · exact Constraint.lowerBound_bounded c _ _ wire (zeroBound c)
      · exact Constraint.upperBound_bounded c _ _ wire (oneBound c)

theorem computeConstraints_bounded (c : Circuit) (trace : List Rational) (valid : c.valid = true)
    (square : c.inputs.length = c.outputs.length) (canonical : ∀ i, (read trace i).valid = true) :
    ∀ row ∈ computeConstraints (c, trace), row.Bounded c := by
  have outputs := valid
  simp only [Circuit.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at outputs
  apply (forall_computeConstraints c trace canonical (Constraint.Bounded c)).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact ⟨Constraint.lowerBound_bounded c _ _ hi (zeroBound c), Constraint.upperBound_bounded c _ _ hi (oneBound c)⟩
  · intro i hi
    exact GateRegion.constraints_bounded c _ i hi (c.gateRegion_bounded valid i hi _)
  · intro i hi
    exact ClampBranch.constraints_bounded c i c.outputs[i] (square.symm ▸ hi)
      (outputs.2 _ (List.getElem_mem hi)) _


theorem Variable.mem_variableColumns (c : Circuit) (v : Variable) :
    v ∈ variableColumns c ↔ v.InCircuit c := by
  cases v <;> simp [Variable.InCircuit, variableColumns]

theorem computeDenseConstraints_bounded (c : Circuit) (trace : List Rational) (valid : c.valid = true)
    (square : c.inputs.length = c.outputs.length) (canonical : ∀ i, (read trace i).valid = true)
    (row : DenseConstraint) (member : row ∈ computeDenseConstraints (c, trace)) :
    let k := 3 * (c.measure + 8) + 2
    row.coefficients.length = c.inputs.length + c.gates.length ∧
      (row.rhs.valid = true ∧ row.rhs.numerator.natAbs ≤ 2^k ∧ row.rhs.denominator ≤ 2^k) ∧
        ∀ q ∈ row.coefficients, q.valid = true ∧ q.numerator.natAbs ≤ 2^k ∧ q.denominator ≤ 2^k := by
  obtain ⟨sparse, hs, rfl⟩ := List.mem_map.mp member
  have ready := computeConstraints_bounded c trace valid square canonical sparse hs
  let k := 3 * (c.measure + 8) + 2
  have cap : c.measure + 8 ≤ k := by unfold k; omega
  refine ⟨by simp [Constraint.dense], ?_, ?_⟩
  · exact ⟨ready.rhs.1, fieldBounds sparse.rhs k (ready.rhs.2.trans cap)⟩
  · intro q hq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
    exact sparse.coefficient_fields v (c.measure + 8) (fun term mem => (ready.terms term mem).1)

theorem computeDenseConstraints_value (c : Circuit) (trace : List Rational) (valid : c.valid = true)
    (square : c.inputs.length = c.outputs.length) (canonical : ∀ i, (read trace i).valid = true)
    (row : Constraint) (member : row ∈ computeConstraints (c, trace)) (ports values : Nat → Rat) :
    (row.dense (variableColumns c)).value ((variableColumns c).map (Variable.value ports values)) =
      row.value ports values := by
  have ready := computeConstraints_bounded c trace valid square canonical row member
  exact row.dense_value _ _ _ (variableColumns_nodup c) ready.count
    (fun term present => ((Rational.valid_iff _).mp (ready.terms term present).1.1).1)
    (fun term present => (Variable.mem_variableColumns c term.2).mpr (ready.terms term present).2)

end TFNP.RationalCircuit
