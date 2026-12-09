import TFNP.Reductions.LinearFixpointToEndOfLine.Region
import TFNP.Data.RationalArithmetic
import TFNP.Problems.ContinuousLocalOpt.Model
import TFNP.Data.Circuit.RationalTrace.Values

/-!
# Sparse rational rows for a fixed-point region

One equality determines each gate wire, and comparator choices give weak
inequalities. Output clamps give inequalities for their chosen branches
and one fixed-point equality per input coordinate.
-/

namespace TFNP.RationalCircuit

inductive Comparison where
  | equal
  | atMost
  deriving DecidableEq, Repr, PTime.Encoding.BinaryEncoding

structure Constraint where
  comparison : Comparison
  terms : List (Rational × Variable)
  rhs : Rational
  deriving Repr, PTime.Encoding.BinaryEncoding

def Constraint.value (row : Constraint) (ports values : Nat → Rat) : Rat :=
  (row.terms.map fun (q, v) => q.toRat * v.value ports values).sum

def Constraint.Holds (ports values : Nat → Rat) (row : Constraint) : Prop :=
  match row.comparison with
  | .equal => row.value ports values = row.rhs.toRat
  | .atMost => row.value ports values ≤ row.rhs.toRat

def Constraint.Approximate (ports values : Nat → Rat) (tol : Rat) (row : Constraint) : Prop :=
  match row.comparison with
  | .equal => |row.rhs.toRat - row.value ports values| ≤ tol
  | .atMost => row.value ports values ≤ row.rhs.toRat

theorem Constraint.Holds.approximate {ports values : Nat → Rat} {row : Constraint} (h : row.Holds ports values)
    (tol : Rat) (nonnegative : 0 ≤ tol) : row.Approximate ports values tol := by
  cases kind : row.comparison with
  | atMost => simpa only [Constraint.Holds, Constraint.Approximate, kind] using h
  | equal =>
    simp only [Constraint.Holds, kind] at h
    simpa only [Constraint.Approximate, kind, h, sub_self, abs_zero] using nonnegative

def Constraint.affineEquality (v : Variable) (f : AffineForm) : Constraint :=
  ⟨.equal, (Rational.one, v) :: f.terms.map (fun (q, w) => (q.negate, w)), f.constant⟩

private theorem affineEquality_value (ports values : Nat → Rat) (v : Variable) (f : AffineForm) :
    (Constraint.affineEquality v f).value ports values =
      v.value ports values - (f.terms.map fun (q, w) => q.toRat * w.value ports values).sum := by
  have negate (terms : List (Rational × Variable)) :
      ((terms.map (fun (q, w) => (q.negate, w))).map (fun (q, w) => q.toRat * w.value ports values)).sum =
        -((terms.map fun (q, w) => q.toRat * w.value ports values).sum) := by
    induction terms with
    | nil => simp
    | cons term tail ih =>
      rcases term with ⟨q, w⟩
      simp only [List.map_cons, List.sum_cons, Rational.negate_toRat, neg_mul, ih, neg_add]
  simp only [Constraint.affineEquality, Constraint.value, List.map_cons, List.sum_cons, Rational.toRat_one,
    one_mul, negate, sub_eq_add_neg]

theorem Constraint.affineEquality_holds (ports values : Nat → Rat) (v : Variable) (f : AffineForm) :
    (Constraint.affineEquality v f).Holds ports values ↔ v.value ports values = f.eval ports values := by
  change (Constraint.affineEquality v f).value ports values = f.constant.toRat ↔ _
  rw [affineEquality_value, AffineForm.eval, sub_eq_iff_eq_add]

theorem Constraint.affineEquality_approximate (ports values : Nat → Rat) (v : Variable) (f : AffineForm) (tol : Rat) :
    (Constraint.affineEquality v f).Approximate ports values tol ↔ |f.eval ports values - v.value ports values| ≤ tol := by
  change |f.constant.toRat - (Constraint.affineEquality v f).value ports values| ≤ tol ↔ _
  rw [affineEquality_value, AffineForm.eval]
  rw [show ∀ a b c : Rat, a - (b - c) = (a + c) - b by intro a b c; ring]

def Constraint.upperBound (v : Variable) (bound : Rational) : Constraint :=
  ⟨.atMost, [(Rational.one, v)], bound⟩

def Constraint.lowerBound (v : Variable) (bound : Rational) : Constraint :=
  ⟨.atMost, [(Rational.one.negate, v)], bound.negate⟩

def Constraint.compareVariables (a b : Variable) : Constraint :=
  ⟨.atMost, [(Rational.one, a), (Rational.one.negate, b)], Rational.zero⟩

@[simp] theorem Constraint.upperBound_holds (ports values : Nat → Rat) (v : Variable) (bound : Rational) :
    (Constraint.upperBound v bound).Holds ports values ↔ v.value ports values ≤ bound.toRat := by
  simp [Constraint.upperBound, Constraint.Holds, Constraint.value]

@[simp] theorem Constraint.lowerBound_holds (ports values : Nat → Rat) (v : Variable) (bound : Rational) :
    (Constraint.lowerBound v bound).Holds ports values ↔ bound.toRat ≤ v.value ports values := by
  simp [Constraint.lowerBound, Constraint.Holds, Constraint.value]

@[simp] theorem Constraint.compareVariables_holds (ports values : Nat → Rat) (a b : Variable) :
    (Constraint.compareVariables a b).Holds ports values ↔ a.value ports values ≤ b.value ports values := by
  simp [Constraint.compareVariables, Constraint.Holds, Constraint.value, ← sub_eq_add_neg]

def GateRegion.constraints (wire : Nat) (region : GateRegion) : List Constraint :=
  Constraint.affineEquality (.wire wire) region.form ::
    region.ordering.toList.map (fun (a, b) => Constraint.compareVariables (.wire a) (.wire b))

theorem GateRegion.constraints_holds (wire : Nat) (region : GateRegion) (ports values : Nat → Rat) :
    (∀ row ∈ region.constraints wire, row.Holds ports values) ↔
      region.Holds values ∧ values wire = region.form.eval ports values := by
  cases h : region.ordering with
  | none =>
    simp [GateRegion.constraints, h, GateRegion.Holds, Constraint.affineEquality_holds, Variable.value]
  | some pair =>
    rcases pair with ⟨a, b⟩
    simp only [GateRegion.constraints, h, Option.toList, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, Constraint.affineEquality_holds, Variable.value,
      Constraint.compareVariables_holds, GateRegion.Holds, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨exact, order⟩
      refine ⟨?_, exact⟩
      rintro i j ⟨rfl, rfl⟩
      exact order.1
    · rintro ⟨order, exact⟩
      exact ⟨exact, order a b ⟨rfl, rfl⟩, fun _ => True.intro⟩

def ClampBranch.inequalities (wire : Nat) : ClampBranch → List Constraint
  | .lower => [Constraint.upperBound (.wire wire) Rational.zero]
  | .interior => [Constraint.lowerBound (.wire wire) Rational.zero, Constraint.upperBound (.wire wire) Rational.one]
  | .upper => [Constraint.lowerBound (.wire wire) Rational.one]

theorem ClampBranch.inequalities_hold (branch : ClampBranch) (wire : Nat) (ports values : Nat → Rat) :
    (∀ row ∈ branch.inequalities wire, row.Holds ports values) ↔ branch.Holds (values wire) := by
  cases branch <;> simp [ClampBranch.inequalities, ClampBranch.Holds, Variable.value]

def ClampBranch.constraints (input wire : Nat) (branch : ClampBranch) : List Constraint :=
  Constraint.affineEquality (.port input) (branch.form wire) :: branch.inequalities wire

theorem ClampBranch.constraints_hold (branch : ClampBranch) (input wire : Nat) (ports values : Nat → Rat) :
    (∀ row ∈ branch.constraints input wire, row.Holds ports values) ↔
      branch.Holds (values wire) ∧ ports input = (branch.form wire).eval ports values := by
  simp only [ClampBranch.constraints, List.forall_mem_cons, Constraint.affineEquality_holds, Variable.value,
    ClampBranch.inequalities_hold, and_comm]


def ClampBranch.fromTraceValue (value : Rational) : ClampBranch :=
  if value.le Rational.zero then .lower
  else if Rational.one.le value then .upper
  else .interior

theorem ClampBranch.fromTraceValue_eq (value : Rational) (h : value.valid = true) :
    ClampBranch.fromTraceValue value = ClampBranch.choose value.toRat := by
  have zero : Rational.zero.valid = true := by simp [Rational.valid_iff, Rational.zero]
  have one : Rational.one.valid = true := by simp [Rational.valid_iff, Rational.one]
  simp only [ClampBranch.fromTraceValue, ClampBranch.choose, Rational.le_iff _ _ h zero,
    Rational.le_iff _ _ one h, Rational.toRat_zero, Rational.toRat_one]

private def cubeConstraints (i : Nat) : List Constraint :=
  [Constraint.lowerBound (.port i) Rational.zero, Constraint.upperBound (.port i) Rational.one]

private def emptyRegion : GateRegion := ⟨⟨Rational.zero, []⟩, none⟩

private def gateConstraints (regions : List GateRegion) (i : Nat) : List Constraint :=
  ((regions[i]?).getD emptyRegion).constraints i

private def clampConstraints (c : Circuit) (trace : List Rational) (i : Nat) : List Constraint :=
  let wire := c.outputs[i]?.getD 0
  (ClampBranch.fromTraceValue (read trace wire)).constraints i wire

/-- Build the constraints for the cube, the selected arithmetic branches,
and the fixed-point equations of the selected output clamps. -/
def computeConstraints (input : Circuit × List Rational) : List Constraint :=
  let (c, trace) := input
  let regions := computeRegions (c, trace)
  (List.range c.inputs.length).flatMap cubeConstraints ++
    ((List.range regions.length).flatMap (gateConstraints regions) ++
      (List.range c.outputs.length).flatMap (clampConstraints c trace))

private theorem flatMap_length_le {α β : Type} (xs : List α) (f : α → List β) (count : Nat)
    (bound : ∀ x ∈ xs, (f x).length ≤ count) :
    (xs.flatMap f).length ≤ xs.length * count := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := bound x (List.mem_cons_self ..)
    have tail := ih (fun y hy => bound y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem computeConstraints_length_le (c : Circuit) (trace : List Rational) :
    (computeConstraints (c,trace)).length ≤ 2*c.inputs.length + 2*c.gates.length + 3*c.outputs.length := by
  let regions := computeRegions (c,trace)
  have cube := flatMap_length_le (List.range c.inputs.length) cubeConstraints 2 (by
    intro i _
    simp [cubeConstraints])
  have gates := flatMap_length_le (List.range regions.length) (gateConstraints regions) 2 (by
    intro i _
    unfold gateConstraints GateRegion.constraints
    cases ((regions[i]?).getD emptyRegion).ordering <;> simp)
  have outputs := flatMap_length_le (List.range c.outputs.length) (clampConstraints c trace) 3 (by
    intro i _
    unfold clampConstraints ClampBranch.constraints
    cases eq : ClampBranch.fromTraceValue (read trace (c.outputs[i]?.getD 0)) <;>
      simp [eq, ClampBranch.inequalities])
  simp only [List.length_range, regions, computeRegions_length] at cube gates outputs
  simp only [computeConstraints, List.length_append, computeRegions_length]
  omega

private theorem gateConstraints_at (c : Circuit) (trace : List Rational)
    (valid : ∀ i, (read trace i).valid = true) (i : Nat) (hi : i < c.gates.length) :
    gateConstraints (computeRegions (c, trace)) i =
      (c.gates[i].region c.gates (c.gates[i].chooseBranch (fun j => (read trace j).toRat))).constraints i := by
  have h : i < (computeRegions (c, trace)).length := computeRegions_length c trace ▸ hi
  simp only [gateConstraints, List.getElem?_eq_getElem h, Option.getD_some, computeRegions_at c trace valid i hi]

private theorem clampConstraints_at (c : Circuit) (trace : List Rational) (i : Nat) (hi : i < c.outputs.length) :
    clampConstraints c trace i = (ClampBranch.fromTraceValue (read trace c.outputs[i])).constraints i c.outputs[i] := by
  simp only [clampConstraints, List.getElem?_eq_getElem hi, Option.getD_some]

theorem forall_computeConstraints (c : Circuit) (trace : List Rational)
    (canonical : ∀ i, (read trace i).valid = true) (P : Constraint → Prop) :
    (∀ row ∈ computeConstraints (c, trace), P row) ↔
      (∀ i < c.inputs.length,
        P (Constraint.lowerBound (.port i) Rational.zero) ∧ P (Constraint.upperBound (.port i) Rational.one)) ∧
      (∀ i (hi : i < c.gates.length),
        ∀ row ∈ (c.gates[i].region c.gates (c.gates[i].chooseBranch (fun j => (read trace j).toRat))).constraints i, P row) ∧
      ∀ i (hi : i < c.outputs.length),
        ∀ row ∈ (ClampBranch.fromTraceValue (read trace c.outputs[i])).constraints i c.outputs[i], P row := by
  simp only [computeConstraints, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, computeRegions_length]
  constructor
  · rintro ⟨cube, gates, out⟩
    refine ⟨fun i hi => by simpa [cubeConstraints] using cube i hi, ?_, ?_⟩
    · intro i hi
      simpa only [gateConstraints_at c trace canonical i hi] using gates i hi
    · intro i hi
      simpa only [clampConstraints_at c trace i hi] using out i hi
  · rintro ⟨cube, gates, out⟩
    refine ⟨fun i hi => by simpa [cubeConstraints] using cube i hi, ?_, ?_⟩
    · intro i hi
      simpa only [gateConstraints_at c trace canonical i hi] using gates i hi
    · intro i hi
      simpa only [clampConstraints_at c trace i hi] using out i hi

theorem computeConstraints_sound (c : Circuit) (trace : List Rational)
    (canonical : ∀ i, (read trace i).valid = true) (ports values : Nat → Rat)
    (holds : ∀ row ∈ computeConstraints (c, trace), row.Holds ports values) :
    (∀ i < c.inputs.length, 0 ≤ ports i ∧ ports i ≤ 1) ∧
      RegionSatisfies c.gates (fun i => (c.gates[i]?.getD (.constant Rational.zero)).chooseBranch
        (fun j => (read trace j).toRat)) ports values ∧
      ∀ i (hi : i < c.outputs.length),
        let wire := c.outputs[i]
        let branch := ClampBranch.fromTraceValue (read trace wire)
        branch.Holds (values wire) ∧ ports i = (branch.form wire).eval ports values := by
  have ⟨cube, gates, out⟩ := (forall_computeConstraints c trace canonical _).mp holds
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simpa only [Constraint.lowerBound_holds, Constraint.upperBound_holds, Variable.value,
      Rational.toRat_zero, Rational.toRat_one] using cube i hi
  · intro i hi
    simpa only [List.getElem?_eq_getElem hi, Option.getD_some] using
      (GateRegion.constraints_holds i _ ports values).mp (gates i hi)
  · intro i hi
    exact (ClampBranch.constraints_hold _ i _ ports values).mp (out i hi)

theorem computeConstraints_sample (c : Circuit) (point : List Rational) (valid : c.valid = true)
    (linear : LinearBlock 0 c.gates) (width : point.length = c.inputs.length)
    (cube : point.all ContinuousLocalOpt.inUnit = true) (tol : Rat) (nonnegative : 0 ≤ tol)
    (residual : ∀ i < c.outputs.length,
        |(ContinuousLocalOpt.onOutput c (c.evaluate point) i).toRat - (read point i).toRat| ≤ tol) :
    ∀ row ∈ computeConstraints (c, c.evaluate point),
      row.Approximate (fun j => (read point j).toRat) (fun j => (read (c.evaluate point) j).toRat) tol := by
  let trace := c.evaluate point
  let inputValue := fun j => (read point j).toRat
  let wireValue := fun j => (read trace j).toRat
  have inUnit (i : Nat) (hi : i < c.inputs.length) : ContinuousLocalOpt.inUnit (read point i) = true := by
    have h : i < point.length := width.symm ▸ hi
    simpa only [RationalCircuit.read, List.getElem?_eq_getElem h, Option.getD_some] using
      List.all_eq_true.mp cube _ (List.getElem_mem h)
  have validPoint : point.all Rational.valid = true := by
    apply List.all_eq_true.mpr
    intro q h
    exact ((ContinuousLocalOpt.inUnit_iff _).mp (List.all_eq_true.mp cube q h)).1
  have evaluated := c.evaluated point valid width.symm validPoint
  change ∀ row ∈ computeConstraints (c, trace), row.Approximate inputValue wireValue tol
  simp only [computeConstraints, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, computeRegions_length]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi row hm
    have bound := ((ContinuousLocalOpt.inUnit_iff _).mp (inUnit i hi)).2
    have rows : ∀ v ∈ cubeConstraints i, v.Holds inputValue wireValue := by
      simpa [cubeConstraints, Variable.value, inputValue] using bound
    exact (rows row hm).approximate tol nonnegative
  · intro i hi row hm
    have canonical : ∀ j, (read trace j).valid = true := c.evaluated_read_valid point
    have conditions := computeRegions_correct c point trace linear canonical evaluated i hi
    let region := (computeRegions (c, trace))[i]'(computeRegions_length c trace ▸ hi)
    have rows : ∀ v ∈ region.constraints i, v.Holds inputValue wireValue :=
      (GateRegion.constraints_holds i region inputValue wireValue).mpr conditions
    have present : row ∈ region.constraints i := by
      have inside : i < (computeRegions (c, trace)).length := computeRegions_length c trace ▸ hi
      simpa only [gateConstraints, region, List.getElem?_eq_getElem inside, Option.getD_some] using hm
    exact (rows row present).approximate tol nonnegative
  · intro i hi row hm
    let w := c.outputs[i]
    let v := read trace w
    let branch := ClampBranch.fromTraceValue v
    have canonical := c.evaluated_read_valid point w
    have condition : branch.Holds (wireValue w) := by
      change (ClampBranch.fromTraceValue v).Holds v.toRat
      rw [ClampBranch.fromTraceValue_eq v canonical]
      exact ClampBranch.choose_holds _
    rw [clampConstraints_at c trace i hi] at hm
    change row ∈ Constraint.affineEquality (.port i) (branch.form w) :: branch.inequalities w at hm
    rcases List.mem_cons.mp hm with rfl | sides
    · rw [Constraint.affineEquality_approximate, Variable.value, ClampBranch.form_eval _ _ _ _ condition]
      have den := ((Rational.valid_iff _).mp canonical).1
      have aware := residual i hi
      simp only [ContinuousLocalOpt.onOutput, List.getElem?_eq_getElem hi, Option.getD_some] at aware
      change |(ContinuousLocalOpt.clamp v).toRat - inputValue i| ≤ tol at aware
      rw [ContinuousLocalOpt.clamp_eq den] at aware
      exact aware
    · exact ((ClampBranch.inequalities_hold branch w inputValue wireValue).mpr condition _ sides).approximate tol nonnegative

end TFNP.RationalCircuit
