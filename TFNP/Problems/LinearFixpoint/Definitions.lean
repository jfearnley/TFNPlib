import TFNP.Problems.ContinuousLocalOpt
import TFNP.Data.Circuit.RationalTrace.Values

/-!
# Exact rational piecewise-linear fixed points

The circuit maps a unit cube to itself by clamping its outputs.
Addition, subtraction, minimum, maximum and multiplication by an explicit
rational literal are allowed. A witness gives a rational point and its
exact arithmetic trace. The verifier checks a polynomial cutoff on the
encoding of the witness.

## References

Etessami and Yannakakis, §5 and Theorem 26 of
[On the Complexity of Nash Equilibria and Other Fixed Points](https://homepages.inf.ed.ac.uk/kousha/nash_focs07_full_j_spec_issue_sub.pdf).
-/

namespace TFNP.LinearFixpoint

open PTime PTime.Encoding RationalCircuit

structure Instance where
  circuit : Circuit
  weights : List Nat
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | fixedPoint (point trace : List Rational)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding checkInputEncoding : Instance × Answer

def isLiteral (gates : List Gate) (i : Nat) : Bool :=
  match gates[i]? with
  | some (.constant _) => true
  | _ => false

def linearGate (gates : List Gate) : Gate → Bool
  | .mul a b => isLiteral gates a || isLiteral gates b
  | _ => true

def Instance.valid (x : Instance) : Bool :=
  x.circuit.checkWeights x.weights && x.circuit.inputs.length == x.circuit.outputs.length &&
    x.circuit.gates.all (linearGate x.circuit.gates)

def Instance.sizeMeasure (x : Instance) : Nat :=
  x.circuit.measure + x.circuit.inputs.length + 1

private theorem instance_size (x : Instance) :
    x.sizeMeasure ≤ 2 * ((Instance.binaryEncoding.encode x).length + 1) := by
  rcases x with ⟨⟨ports, gates, outs⟩, weights⟩
  let c : Circuit := ⟨ports, gates, outs⟩
  have cBound := c.measure_le_size
  change c.measure + ports.length + 1 ≤
    2 * ((constructor 0 (Circuit.binaryEncoding.encode c ++ (outputPortsEncoding.encode weights ++ []))).length + 1)
  have portsBound : ports.length ≤ (Circuit.binaryEncoding.encode c).length := by
    change ports.length ≤ (constructor 0 (unitPortsEncoding.encode ports ++
      (gateListEncoding.encode gates ++ (outputPortsEncoding.encode outs ++ [])))).length
    simp only [constructor, List.length_append, BooleanCircuit.unitList_encode, BooleanCircuit.encodeUnitList_length]
    omega
  simp only [constructor, List.length_append]
  omega

def Instance.cutoff (x : Instance) : Nat :=
  let n := x.sizeMeasure
  let n2 := n * n
  let n4 := n2 * n2
  10000 * (n4 * n4)

theorem Instance.cutoff_eq (x : Instance) : x.cutoff = 10000 * x.sizeMeasure^8 := by
  unfold Instance.cutoff
  ring

def Answer.encodedLength : Answer → Nat
  | .invalidInstance => 1
  | .fixedPoint p trace => 3 + ContinuousLocalOpt.rationalListLength p +
      ContinuousLocalOpt.rationalListLength trace

private theorem Answer.encodedLength_eq (a : Answer) :
    a.encodedLength = (Answer.binaryEncoding.encode a).length := by
  cases a with
  | invalidInstance =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | fixedPoint p trace =>
    change 3 + ContinuousLocalOpt.rationalListLength p + ContinuousLocalOpt.rationalListLength trace =
      (constructor 1 (ContinuousLocalOpt.rationalListEncoding.encode p ++
        (ContinuousLocalOpt.rationalListEncoding.encode trace ++ []))).length
    simp only [ContinuousLocalOpt.rationalListLength_eq, constructor, encodeNat_one, List.length_append,
      List.length_cons, List.length_nil]
    omega

def isFixed (c : Circuit) (point trace : List Rational) : Bool :=
  (List.range point.length).all fun i =>
    equalRaw (read point i) (ContinuousLocalOpt.onOutput c trace i)

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .fixedPoint p trace) =>
    x.valid && p.length == x.circuit.inputs.length &&
      p.all ContinuousLocalOpt.inUnit && checkTrace x.circuit p trace &&
      isFixed x.circuit p trace && (Answer.fixedPoint p trace).encodedLength ≤ x.cutoff

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

theorem checked_point_coordinate_le {x : Instance} {point trace : List Rational}
    (accepted : IsSolution x (.fixedPoint point trace)) {q : Rational} (member : q ∈ point) :
    q.encodedLength ≤ x.cutoff := by
  have length (qs : List Rational) (present : q ∈ qs) :
      q.encodedLength ≤ (ContinuousLocalOpt.rationalListEncoding.encode qs).length := by
    induction qs with
    | nil => simp at present
    | cons r rs ih =>
      change q.encodedLength ≤ (constructor 1 (Rational.binaryEncoding.encode r ++
        (ContinuousLocalOpt.rationalListEncoding.encode rs ++ []))).length
      simp only [constructor, List.length_append, List.length_nil, ← Rational.encodedLength_eq]
      rcases List.mem_cons.mp present with rfl | tail
      · omega
      · have bound := ih tail
        omega
  have cutoff := accepted
  simp only [IsSolution, check, Bool.and_eq_true, decide_eq_true_eq] at cutoff
  have size := cutoff.2
  have field := length point member
  rw [← ContinuousLocalOpt.rationalListLength_eq] at field
  exact field.trans (by simp only [Answer.encodedLength] at size; omega)

/-- A checked point satisfies the mathematical fixed-point equations for
the clamped circuit. -/
theorem checked_fixedPoint {x : Instance} {point trace : List Rational}
    (accepted : IsSolution x (.fixedPoint point trace)) :
    x.valid = true ∧ point.length = x.circuit.inputs.length ∧
      (∀ i < point.length, ContinuousLocalOpt.inUnit (read point i) = true) ∧
      ∀ i < point.length, (read point i).toRat =
        (ContinuousLocalOpt.onOutput x.circuit (x.circuit.evaluate point) i).toRat := by
  simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨⟨⟨valid, width⟩, inCube⟩, exactTrace⟩, fixed⟩, _⟩ := accepted
  have traceEq := checkTrace_unique exactTrace
  have entries (i : Nat) (h : i < point.length) : ContinuousLocalOpt.inUnit (read point i) = true := by
    simpa only [RationalCircuit.read, List.getElem?_eq_getElem h, Option.getD_some] using
      inCube _ (List.getElem_mem h)
  refine ⟨valid, width, entries, ?_⟩
  intro i hi
  have hp := ((Rational.valid_iff _).mp ((ContinuousLocalOpt.inUnit_iff _).mp (entries i hi)).1).1
  have outputValid : (ContinuousLocalOpt.onOutput x.circuit (x.circuit.evaluate point) i).valid = true :=
    ContinuousLocalOpt.clamp_valid (x.circuit.evaluated_read_valid _ _)
  have ho := ((Rational.valid_iff _).mp outputValid).1
  simp only [isFixed, List.all_eq_true, List.mem_range, traceEq] at fixed
  exact (equalRaw_iff hp ho).mp (fixed i hi)

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 2560000 8).eval (Instance.binaryEncoding.encode x).length := by
  let n := (Instance.binaryEncoding.encode x).length + 1
  have size : x.sizeMeasure ≤ 2*n := instance_size x
  have cap := x.cutoff_eq
  have large : x.cutoff ≤ 2560000 * n^8 := by
    rw [cap]
    calc
      _ ≤ 10000*(2*n)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 8)
      _ = _ := by ring
  cases a with
  | invalidInstance =>
    rw [← Answer.encodedLength_eq]
    change 1 ≤ 2560000 * n^8
    have nz : 1 ≤ n := by simp [n]
    have pos := Nat.one_le_pow 8 n nz
    omega
  | fixedPoint p trace =>
    simp only [IsSolution, check, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← Answer.encodedLength_eq]
    exact h.2.trans large

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨2560000, 8⟩
  answer_length_le := answer_length

end TFNP.LinearFixpoint
