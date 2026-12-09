import TFNP.Data.Circuit.RationalTrace.Blocks

/-!
# Linear constraints for the branches of a piecewise-linear circuit

Use one variable for every input and every gate. Selecting a side of a
minimum or maximum adds one inequality and an equality with the selected
wire. Literal multiplication keeps the original coefficient, so the local
constraints never need symbolic expansion through the circuit.

## References

Etessami and Yannakakis, Theorems 24 and 26 of
[On the Complexity of Nash Equilibria and Other Fixed Points](https://homepages.inf.ed.ac.uk/kousha/nash_focs07_full_j_spec_issue_sub.pdf).
-/

namespace TFNP.RationalCircuit

inductive Variable where
  | port (index : Nat)
  | wire (index : Nat)
  deriving DecidableEq, Repr, PTime.Encoding.BinaryEncoding

structure AffineForm where
  constant : Rational
  terms : List (Rational × Variable)
  deriving Repr, PTime.Encoding.BinaryEncoding

def Variable.value (ports values : Nat → Rat) : Variable → Rat
  | .port i => ports i
  | .wire i => values i

def AffineForm.eval (ports values : Nat → Rat) (f : AffineForm) : Rat :=
  f.constant.toRat + (f.terms.map fun (q, v) => q.toRat * v.value ports values).sum

private def direct (v : Variable) : AffineForm := ⟨Rational.zero, [(Rational.one, v)]⟩

/-- The value of a gate in a region and the comparison, if any, that
allows the chosen affine expression on the closed region. -/
structure GateRegion where
  form : AffineForm
  ordering : Option (Nat × Nat)
  deriving Repr, PTime.Encoding.BinaryEncoding

def GateRegion.Holds (values : Nat → Rat) (r : GateRegion) : Prop :=
  ∀ a b, r.ordering = some (a, b) → values a ≤ values b

def coefficientAt (gates : List Gate) (i : Nat) : Option Rational :=
  match gates[i]? with
  | some (.constant q) => some q
  | _ => none

theorem coefficientAt_eq_some {gates : List Gate} {i : Nat} {q : Rational} :
    coefficientAt gates i = some q ↔ gates[i]? = some (.constant q) := by
  unfold coefficientAt
  split <;> rename_i e
  · constructor
    · intro eq
      cases eq
      exact e
    · intro eq
      rw [e] at eq
      cases eq
      rfl
  · constructor
    · simp
    · intro impossible
      exact (e q impossible).elim

private def Gate.minRegion (takeLeft : Bool) (a b : Nat) : GateRegion :=
  if takeLeft then ⟨direct (.wire a), some (a, b)⟩ else ⟨direct (.wire b), some (b, a)⟩

private def Gate.maxRegion (takeLeft : Bool) (a b : Nat) : GateRegion :=
  if takeLeft then ⟨direct (.wire a), some (b, a)⟩ else ⟨direct (.wire b), some (a, b)⟩

def Gate.region (gates : List Gate) (takeLeft : Bool) : Gate → GateRegion
  | .input i => ⟨direct (.port i), none⟩
  | .constant q => ⟨⟨q, []⟩, none⟩
  | .add a b => ⟨⟨Rational.zero, [(Rational.one, .wire a), (Rational.one, .wire b)]⟩, none⟩
  | .sub a b => ⟨⟨Rational.zero, [(Rational.one, .wire a), (⟨-1, 1⟩, .wire b)]⟩, none⟩
  | .mul a b =>
    match coefficientAt gates a with
    | some q => ⟨⟨Rational.zero, [(q, .wire b)]⟩, none⟩
    | none => match coefficientAt gates b with
      | some q => ⟨⟨Rational.zero, [(q, .wire a)]⟩, none⟩
      | none => ⟨⟨Rational.zero, []⟩, none⟩
  | .min a b => Gate.minRegion takeLeft a b
  | .max a b => Gate.maxRegion takeLeft a b

def Gate.chooseBranch (values : Nat → Rat) : Gate → Bool
  | .min a b => decide (values a ≤ values b)
  | .max a b => decide (values b ≤ values a)
  | _ => true

theorem Gate.chosenRegion_holds (gates : List Gate) (values : Nat → Rat) (gate : Gate) :
    (gate.region gates (gate.chooseBranch values)).Holds values := by
  cases gate with
  | input i => simp [Gate.region, GateRegion.Holds]
  | constant q => simp [Gate.region, GateRegion.Holds]
  | add a b => simp [Gate.region, GateRegion.Holds]
  | sub a b => simp [Gate.region, GateRegion.Holds]
  | mul a b =>
    simp only [Gate.region]
    split
    · simp [GateRegion.Holds]
    · split <;> simp [GateRegion.Holds]
  | min a b =>
    by_cases h : values a ≤ values b
    · simp [Gate.region, Gate.chooseBranch, Gate.minRegion, h, GateRegion.Holds]
    · simp [Gate.region, Gate.chooseBranch, Gate.minRegion, h, (le_of_not_ge h : values b ≤ values a), GateRegion.Holds]
  | max a b =>
    by_cases h : values b ≤ values a
    · simp [Gate.region, Gate.chooseBranch, Gate.maxRegion, h, GateRegion.Holds]
    · simp [Gate.region, Gate.chooseBranch, Gate.maxRegion, h, (le_of_not_ge h : values a ≤ values b), GateRegion.Holds]

/-- Interpreting a gate's selected affine expression gives the gate value
whenever the selected region and the literal equations hold. -/
theorem Gate.region_eval (gates : List Gate) (ports values : Nat → Rat) (gate : Gate) (takeLeft : Bool)
    (member : gate ∈ gates) (linear : LinearBlock 0 gates)
    (literal : ∀ i q, coefficientAt gates i = some q → values i = q.toRat)
    (holds : (gate.region gates takeLeft).Holds values) :
    (gate.region gates takeLeft).form.eval ports values = gate.eval ports values := by
  have negOne : (⟨-1, 1⟩ : Rational).toRat = -1 := by simp [Rational.toRat_eq_div]
  cases gate with
  | input i => simp [Gate.region, AffineForm.eval, Gate.eval, direct, Variable.value]
  | constant q => simp [Gate.region, AffineForm.eval, Gate.eval]
  | add a b => simp [Gate.region, AffineForm.eval, Gate.eval, Variable.value]
  | sub a b => simp [Gate.region, AffineForm.eval, Gate.eval, Variable.value, negOne, sub_eq_add_neg]
  | mul a b =>
    have sides : (∃ q, coefficientAt gates a = some q) ∨ (∃ q, coefficientAt gates b = some q) :=
      (linear a b member).imp
        (fun ⟨q, _, h⟩ => ⟨q, coefficientAt_eq_some.mpr (by simpa only [Nat.sub_zero] using h)⟩)
        (fun ⟨q, _, h⟩ => ⟨q, coefficientAt_eq_some.mpr (by simpa only [Nat.sub_zero] using h)⟩)
    cases ha : coefficientAt gates a with
    | some q => simp [Gate.region, ha, AffineForm.eval, Gate.eval, Variable.value, literal a q ha]
    | none =>
      have ⟨q, hb⟩ := sides.resolve_left (by simp [ha])
      simp [Gate.region, ha, hb, AffineForm.eval, Gate.eval, Variable.value, literal b q hb, mul_comm]
  | min a b =>
    cases takeLeft
    · have h := holds b a rfl
      simp [Gate.region, Gate.eval, Gate.minRegion, direct, AffineForm.eval, Variable.value, min_eq_right h]
    · have h := holds a b rfl
      simp [Gate.region, Gate.eval, Gate.minRegion, direct, AffineForm.eval, Variable.value, min_eq_left h]
  | max a b =>
    cases takeLeft
    · have h := holds a b rfl
      simp [Gate.region, Gate.eval, Gate.maxRegion, direct, AffineForm.eval, Variable.value, max_eq_right h]
    · have h := holds b a rfl
      simp [Gate.region, Gate.eval, Gate.maxRegion, direct, AffineForm.eval, Variable.value, max_eq_left h]


/-- A closed linear region is defined by the local comparator inequalities
and one affine equality for each gate variable. -/
def RegionSatisfies (gates : List Gate) (branches : Nat → Bool) (ports values : Nat → Rat) : Prop :=
  ∀ i (hi : i < gates.length), let r := gates[i].region gates (branches i)
    r.Holds values ∧ values i = r.form.eval ports values

theorem RegionSatisfies.evaluated {gates : List Gate} {branches : Nat → Bool} {ports values : Nat → Rat}
    (h : RegionSatisfies gates branches ports values) (linear : LinearBlock 0 gates) :
    Evaluated ports values 0 gates := by
  have literal (i : Nat) (q : Rational) (atGate : coefficientAt gates i = some q) : values i = q.toRat := by
    obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp (coefficientAt_eq_some.mp atGate)
    have row := (h i hi).2
    simpa only [eq, Gate.region, AffineForm.eval, List.map_nil, List.sum_nil, add_zero] using row
  intro i hi
  have row := h i hi
  rw [Nat.zero_add, row.2]
  exact Gate.region_eval gates ports values _ _ (List.getElem_mem hi) linear literal row.1

theorem Evaluated.regionSatisfies {gates : List Gate} {ports values : Nat → Rat}
    (eval : Evaluated ports values 0 gates) (linear : LinearBlock 0 gates) :
    RegionSatisfies gates (fun i => (gates[i]?.getD (.constant Rational.zero)).chooseBranch values) ports values := by
  have literal (i : Nat) (q : Rational) (atGate : coefficientAt gates i = some q) : values i = q.toRat := by
    obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp (coefficientAt_eq_some.mp atGate)
    simpa only [Nat.zero_add, eq, Gate.eval] using eval i hi
  intro i hi
  simp only [List.getElem?_eq_getElem hi, Option.getD_some]
  have holds := Gate.chosenRegion_holds gates values gates[i]
  have row := Gate.region_eval gates ports values _ _ (List.getElem_mem hi) linear literal holds
  exact ⟨holds, (by simpa only [Nat.zero_add] using eval i hi : values i = gates[i].eval ports values).trans row.symm⟩

private def Gate.chooseFromTrace (values : List Rational) : Gate → Bool
  | .min a b => (read values a).le (read values b)
  | .max a b => (read values b).le (read values a)
  | _ => true

private theorem Gate.chooseFromTrace_eq (values : List Rational) (gate : Gate)
    (valid : ∀ i, (read values i).valid = true) :
    gate.chooseFromTrace values = gate.chooseBranch (fun i => (read values i).toRat) := by
  cases gate <;> try rfl
  all_goals
    rw [Bool.eq_iff_iff]
    simp only [Gate.chooseFromTrace, Gate.chooseBranch, decide_eq_true_eq]
    exact Rational.le_iff _ _ (valid _) (valid _)

/-- Generate the local linear constraints for the branches selected by the trace. -/
def computeRegions (input : Circuit × List Rational) : List GateRegion :=
  let (c, values) := input
  c.gates.map fun gate => gate.region c.gates (gate.chooseFromTrace values)

@[simp] theorem computeRegions_length (c : Circuit) (values : List Rational) :
    (computeRegions (c, values)).length = c.gates.length := List.length_map _

theorem computeRegions_at (c : Circuit) (values : List Rational)
    (valid : ∀ i, (read values i).valid = true) (i : Nat) (hi : i < c.gates.length) :
    (computeRegions (c, values))[i]'(computeRegions_length c values ▸ hi) =
      c.gates[i].region c.gates (c.gates[i].chooseBranch (fun j => (read values j).toRat)) := by
  simp only [computeRegions, List.getElem_map, Gate.chooseFromTrace_eq values _ valid]

theorem computeRegions_correct (c : Circuit) (ports values : List Rational) (linear : LinearBlock 0 c.gates)
    (valid : ∀ i, (read values i).valid = true)
    (trace : Evaluated (fun i => (read ports i).toRat) (fun i => (read values i).toRat) 0 c.gates)
    (i : Nat) (hi : i < c.gates.length) :
    let r := (computeRegions (c, values))[i]'(computeRegions_length c values ▸ hi)
    r.Holds (fun j => (read values j).toRat) ∧
      (read values i).toRat = r.form.eval (fun j => (read ports j).toRat) (fun j => (read values j).toRat) := by
  have correct := trace.regionSatisfies linear i hi
  simp only [List.getElem?_eq_getElem hi, Option.getD_some] at correct
  simpa only [computeRegions_at c values valid i hi] using correct

ptime_compile computeRegions

/-- The three affine pieces of a clamped output. -/
inductive ClampBranch where
  | lower
  | interior
  | upper
  deriving DecidableEq, Repr, PTime.Encoding.BinaryEncoding

def ClampBranch.choose (v : Rat) : ClampBranch :=
  if v ≤ 0 then .lower else if 1 ≤ v then .upper else .interior

def ClampBranch.Holds (v : Rat) : ClampBranch → Prop
  | .lower => v ≤ 0
  | .interior => 0 ≤ v ∧ v ≤ 1
  | .upper => 1 ≤ v

def ClampBranch.form (i : Nat) : ClampBranch → AffineForm
  | .lower => ⟨Rational.zero, []⟩
  | .interior => direct (.wire i)
  | .upper => ⟨Rational.one, []⟩

theorem ClampBranch.choose_holds (v : Rat) : (ClampBranch.choose v).Holds v := by
  unfold ClampBranch.choose
  split
  · assumption
  · next lower =>
    split
    · assumption
    · next upper =>
      exact ⟨(le_of_not_ge lower : 0 ≤ v), (le_of_not_ge upper : v ≤ 1)⟩

theorem ClampBranch.form_eval (branch : ClampBranch) (ports values : Nat → Rat) (i : Nat)
    (h : branch.Holds (values i)) :
    (branch.form i).eval ports values = max 0 (min 1 (values i)) := by
  cases branch with
  | lower =>
    have low : values i ≤ 0 := h
    have below : values i ≤ 1 := low.trans (by decide)
    simp [ClampBranch.form, AffineForm.eval, min_eq_right below, max_eq_left low]
  | interior =>
    obtain ⟨zero, one⟩ := h
    simp [ClampBranch.form, direct, AffineForm.eval, Variable.value, min_eq_right one, max_eq_right zero]
  | upper =>
    have high : 1 ≤ values i := h
    simp [ClampBranch.form, AffineForm.eval, min_eq_left high]

end TFNP.RationalCircuit
