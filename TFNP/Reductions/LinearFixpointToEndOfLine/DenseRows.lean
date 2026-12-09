import TFNP.Reductions.LinearFixpointToEndOfLine.Constraints
import TFNP.Data.Circuit.RationalTrace.Measure

/-!
# Dense rational rows for a fixed-point region

The columns list the input variables followed by the arithmetic wires.
Every generated sparse row has at most three terms, so collecting repeated
variables requires only two rational additions per coefficient.
-/

namespace TFNP.RationalCircuit

structure DenseConstraint where
  comparison : Comparison
  coefficients : List Rational
  rhs : Rational
  deriving Repr, PTime.Encoding.BinaryEncoding

private def contribution (v : Variable) : Option (Rational × Variable) → Rational
  | none => Rational.zero
  | some (q, w) => if w == v then q else Rational.zero

def Constraint.coefficient (row : Constraint) (v : Variable) : Rational :=
  ((contribution v row.terms[0]?).add (contribution v row.terms[1]?)).add (contribution v row.terms[2]?)

private theorem contribution_nonzero (v : Variable) (terms : List (Rational × Variable)) (i : Nat)
    (positive : ∀ q ∈ terms, 0 < q.1.denominator) : (contribution v terms[i]?).denominator ≠ 0 := by
  cases h : terms[i]? with
  | none => simp [contribution, Rational.zero]
  | some t =>
    obtain ⟨hi, read⟩ := List.getElem?_eq_some_iff.mp h
    have mem : t ∈ terms := read ▸ List.getElem_mem hi
    rcases t with ⟨q, w⟩
    simp only [contribution, beq_iff_eq]
    split
    · exact (positive _ mem).ne'
    · decide

private theorem add_denominator_nonzero (a b : Rational) : (a.add b).denominator ≠ 0 := by
  have h : (a.add b).valid = true := Rational.normalize_valid _
  exact ((Rational.valid_iff _).mp h).1.ne'

private theorem contribution_value (v : Variable) (q : Rational) (w : Variable) :
    (contribution v (some (q, w))).toRat = if w = v then q.toRat else 0 := by
  simp only [contribution, beq_iff_eq]
  split <;> simp

theorem Constraint.coefficient_eq_sum (row : Constraint) (v : Variable) (few : row.terms.length ≤ 3)
    (positive : ∀ q ∈ row.terms, 0 < q.1.denominator) : (row.coefficient v).toRat =
      (row.terms.map fun (q, w) => if w = v then q.toRat else 0).sum := by
  let ts := row.terms
  have nonzero (i : Nat) : (contribution v ts[i]?).denominator ≠ 0 := contribution_nonzero v ts i positive
  change (((contribution v ts[0]?).add (contribution v ts[1]?)).add (contribution v ts[2]?)).toRat = _
  rw [Rational.add_toRat _ _ (add_denominator_nonzero _ _) (nonzero 2), Rational.add_toRat _ _ (nonzero 0) (nonzero 1)]
  change (contribution v ts[0]?).toRat + (contribution v ts[1]?).toRat + (contribution v ts[2]?).toRat =
    (ts.map fun (q, w) => if w = v then q.toRat else 0).sum
  change ts.length ≤ 3 at few
  have emptyContribution : contribution v none = Rational.zero := rfl
  rcases ts with _ | ⟨a, b⟩
  · simp [emptyContribution]
  rcases b with _ | ⟨b, c⟩
  · rcases a
    simp [contribution_value, emptyContribution]
  rcases c with _ | ⟨c, rest⟩
  · rcases a
    rcases b
    simp [contribution_value, emptyContribution]
  have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at few; omega)
  subst rest
  rcases a
  rcases b
  rcases c
  simp [contribution_value, add_assoc]

private def FieldsFit (q : Rational) (width : Nat) : Prop :=
  q.valid = true ∧ q.numerator.natAbs ≤ 2^width ∧ q.denominator ≤ 2^width

private theorem normalize_fields_le (q : Rational) (positive : 0 < q.denominator) :
    q.normalize.numerator.natAbs ≤ q.numerator.natAbs ∧ q.normalize.denominator ≤ q.denominator := by
  simp only [Rational.normalize, beq_iff_eq, positive.ne', ↓reduceIte]
  exact ⟨Int.natAbs_ediv_le_natAbs .., Nat.div_le_self ..⟩

private theorem add_fieldsFit (a b : Rational) (u v : Nat) (ha : FieldsFit a u) (hb : FieldsFit b v) :
    FieldsFit (a.add b) (u + v + 1) := by
  let raw := a.addRaw b
  have pos := Rational.addRaw_pos ((Rational.valid_iff _).mp ha.1).1 ((Rational.valid_iff _).mp hb.1).1
  obtain ⟨n, d⟩ := normalize_fields_le raw pos
  change raw.normalize.valid = true ∧
    raw.normalize.numerator.natAbs ≤ 2^(u+v+1) ∧ raw.normalize.denominator ≤ 2^(u+v+1)
  refine ⟨Rational.normalize_valid _, n.trans ?_, d.trans ?_⟩
  · unfold raw Rational.addRaw
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul, Int.natAbs_mul]
    change a.numerator.natAbs * b.denominator + b.numerator.natAbs * a.denominator ≤ 2^(u+v+1)
    calc
      _ ≤ 2^u * 2^v + 2^v * 2^u := Nat.add_le_add (Nat.mul_le_mul ha.2.1 hb.2.2) (Nat.mul_le_mul hb.2.1 ha.2.2)
      _ = _ := by rw [pow_succ, pow_add]; ring
  · change a.denominator * b.denominator ≤ 2^(u+v+1)
    have fields := Nat.mul_le_mul ha.2.2 hb.2.2
    exact fields.trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

theorem Constraint.coefficient_fields (row : Constraint) (v : Variable) (width : Nat)
    (bounds : ∀ term ∈ row.terms, term.1.valid = true ∧ term.1.encodedLength ≤ width) :
    (row.coefficient v).valid = true ∧
      (row.coefficient v).numerator.natAbs ≤ 2^(3*width+2) ∧ (row.coefficient v).denominator ≤ 2^(3*width+2) := by
  have zero : FieldsFit Rational.zero width := by
    refine ⟨by simp [Rational.zero, Rational.valid_iff], Nat.zero_le _, ?_⟩
    exact Nat.one_le_pow _ _ (by decide)
  have selected (i : Nat) : FieldsFit (contribution v row.terms[i]?) width := by
    cases h : row.terms[i]? with
    | none => exact zero
    | some t =>
      obtain ⟨hi, read⟩ := List.getElem?_eq_some_iff.mp h
      have present : t ∈ row.terms := read ▸ List.getElem_mem hi
      rcases t with ⟨q, w⟩
      have valueBound := bounds _ present
      simp only [contribution, beq_iff_eq]
      split
      · exact ⟨valueBound.1, fieldBounds q width valueBound.2⟩
      · exact zero
  have first := add_fieldsFit _ _ width width (selected 0) (selected 1)
  have sum := add_fieldsFit _ _ _ width first (selected 2)
  change FieldsFit (row.coefficient v) (width + width + 1 + width + 1) at sum
  rw [show width + width + 1 + width + 1 = 3*width+2 by omega] at sum
  exact sum

def variableColumns (c : Circuit) : List Variable :=
  (List.range c.inputs.length).map Variable.port ++ (List.range c.gates.length).map Variable.wire

@[simp] theorem variableColumns_length (c : Circuit) : (variableColumns c).length = c.inputs.length + c.gates.length := by
  simp [variableColumns]

theorem variableColumns_nodup (c : Circuit) : (variableColumns c).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_range.map (by intro _ _ h; cases h; rfl),
    List.nodup_range.map (by intro _ _ h; cases h; rfl), ?_⟩
  intro a inPorts b inWires same
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp inPorts
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp inWires
  cases same

def Constraint.dense (row : Constraint) (columns : List Variable) : DenseConstraint :=
  ⟨row.comparison, columns.map row.coefficient, row.rhs⟩

def DenseConstraint.value (row : DenseConstraint) (sample : List Rat) : Rat :=
  ((row.coefficients.zip sample).map fun (q, x) => q.toRat * x).sum

private theorem sum_map_add (xs : List α) (f g : α → Rat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem sum_at_column (columns : List Variable) (lookup : Variable → Rat) (w : Variable)
    (weight : Rat) (unique : columns.Nodup) (member : w ∈ columns) :
    (columns.map fun v => (if w = v then weight else 0) * lookup v).sum = weight * lookup w := by
  induction columns with
  | nil => simp at member
  | cons column tail ih =>
    have facts := List.nodup_cons.mp unique
    by_cases same : w = column
    · subst column
      have rest : (tail.map fun v => (if w = v then weight else 0) * lookup v).sum = 0 := by
        have allZero : tail.map (fun v => (if w = v then weight else 0) * lookup v) = tail.map (fun _ => (0 : Rat)) := by
          apply List.map_congr_left
          intro v hv
          have distinct : w ≠ v := fun eq => facts.1 (eq.symm ▸ hv)
          simp [distinct]
        rw [allZero]
        simp
      rw [List.map_cons, List.sum_cons, ite_eq_left (show w = w from rfl), rest, add_zero]
    · have later := (List.mem_cons.mp member).resolve_left same
      simp only [List.map_cons, List.sum_cons, ite_eq_right same, zero_mul, zero_add]
      exact ih facts.2 later

private theorem sum_by_column (columns : List Variable) (lookup : Variable → Rat)
    (unique : columns.Nodup) (terms : List (Rational × Variable))
    (included : ∀ entry ∈ terms, entry.2 ∈ columns) :
    (columns.map fun v => ((terms.map fun (q, w) => if w = v then q.toRat else 0).sum) * lookup v).sum =
      (terms.map fun (q, w) => q.toRat * lookup w).sum := by
  induction terms with
  | nil => simp
  | cons term terms ih =>
    rcases term with ⟨q, w⟩
    simp only [List.map_cons, List.sum_cons, add_mul, sum_map_add]
    rw [sum_at_column columns lookup w q.toRat unique (included _ (List.mem_cons_self ..)),
      ih (fun u hu => included u (List.mem_cons_of_mem _ hu))]

theorem Constraint.dense_value (row : Constraint) (columns : List Variable) (ports values : Nat → Rat)
    (unique : columns.Nodup) (few : row.terms.length ≤ 3) (positive : ∀ q ∈ row.terms, 0 < q.1.denominator)
    (included : ∀ term ∈ row.terms, term.2 ∈ columns) :
    (row.dense columns).value (columns.map (Variable.value ports values)) = row.value ports values := by
  let lookup := Variable.value ports values
  have layout (cols : List Variable) :
      (row.dense cols).value (cols.map lookup) = (cols.map fun v => (row.coefficient v).toRat * lookup v).sum := by
    induction cols with
    | nil => rfl
    | cons v cols ih =>
      change (row.coefficient v).toRat * lookup v + (row.dense cols).value (cols.map lookup) = _
      rw [ih]
      rfl
  rw [layout]
  simp only [Constraint.coefficient_eq_sum row _ few positive]
  exact sum_by_column columns lookup unique row.terms included

def computeDenseConstraints (input : Circuit × List Rational) : List DenseConstraint :=
  (computeConstraints input).map fun row => row.dense (variableColumns input.1)

ptime_compile computeDenseConstraints

end TFNP.RationalCircuit
