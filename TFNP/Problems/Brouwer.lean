import TFNP.Problems.ContinuousLocalOpt

/-!
# Approximate Brouwer fixed points for nonlinear rational circuits

The circuit has equally many inputs and outputs, and its outputs are clamped
to the unit cube. Products of two wires are permitted with checked
multiplication weights. Distances are measured in the sup norm.

The instance gives a positive mesh denominator, a positive rational
tolerance, and a natural Lipschitz bound. The mesh is fine enough when
`(L + 2) / mesh ≤ ε`. Points on this mesh carry exact arithmetic traces.
An answer gives a point with residual at most `ε` or two points witnessing
a violation of the advertised Lipschitz bound.

## References

Fearnley, Goldberg, Hollender and Savani, Definition 11 of
[The Complexity of Gradient Descent](https://arxiv.org/pdf/2011.01929v4),
formulate General-Brouwer with an approximate fixed point or a Lipschitz
violation. This version uses the clamped map on a cube and mesh witnesses.
-/

namespace TFNP.Brouwer

open PTime PTime.Encoding RationalCircuit ContinuousLocalOpt

structure Instance where
  circuit : Circuit
  weights : List Nat
  mesh : Nat
  epsilon : Rational
  lipschitz : Nat
  deriving Repr, DecidableEq, BinaryEncoding

structure Sample where
  point : List Rational
  trace : List Rational
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | approximate (sample : Sample)
  | lipschitzViolation (left right : Sample) (axis : Nat)
  deriving Repr, DecidableEq, BinaryEncoding

def Instance.valid (x : Instance) : Bool :=
  x.circuit.checkWeights x.weights && x.circuit.inputs.length == x.circuit.outputs.length &&
    0 < x.mesh && 0 < x.epsilon.denominator && 0 < x.epsilon.numerator &&
    (⟨Int.ofNat (x.lipschitz + 2), x.mesh⟩ : Rational).le x.epsilon

def Sample.check (x : Instance) (sample : Sample) : Bool :=
  sample.point.length == x.circuit.inputs.length &&
    sample.point.all (fun q => inUnit q && x.mesh % q.denominator == 0) &&
    checkTrace x.circuit sample.point sample.trace

def absoluteDifference (a b : Rational) : Rational :=
  let d := a.subRaw b
  ⟨Int.ofNat d.numerator.natAbs, d.denominator⟩

def approximate (x : Instance) (sample : Sample) : Bool :=
  (List.range x.circuit.inputs.length).all fun i =>
    (absoluteDifference (onOutput x.circuit sample.trace i) (read sample.point i)).le x.epsilon

def violatesLipschitz (x : Instance) (left right : Sample) (axis : Nat) : Bool :=
  axis < x.circuit.outputs.length &&
    let gap := absoluteDifference (onOutput x.circuit left.trace axis) (onOutput x.circuit right.trace axis)
    let scale : Rational := ⟨Int.ofNat x.lipschitz, 1⟩
    (List.range x.circuit.inputs.length).all fun j =>
      let distance := absoluteDifference (read left.point j) (read right.point j)
      !(gap.le (scale.mulRaw distance))

def Sample.encodedLength (sample : Sample) : Nat :=
  1 + rationalListLength sample.point + rationalListLength sample.trace

theorem Sample.encodedLength_eq (sample : Sample) :
    sample.encodedLength = (Sample.binaryEncoding.encode sample).length := by
  rcases sample with ⟨point, trace⟩
  change 1 + rationalListLength point + rationalListLength trace =
    (constructor 0 (rationalListEncoding.encode point ++ (rationalListEncoding.encode trace ++ []))).length
  simp only [rationalListLength_eq, constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil]
  omega

private def natLength (n : Nat) : Nat := 2 * Rational.bitCount n + 1

private theorem natLength_eq (n : Nat) : natLength n = (encodeNat n).length := by
  rw [natLength, Rational.bitCount_eq, encodeNat_length]

def Answer.encodedLength : Answer → Nat
  | .invalidInstance => 1
  | .approximate sample => 3 + sample.encodedLength
  | .lipschitzViolation left right axis => 5 + left.encodedLength + right.encodedLength + natLength axis

theorem Answer.encodedLength_eq (a : Answer) :
    a.encodedLength = (Answer.binaryEncoding.encode a).length := by
  cases a with
  | invalidInstance =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | approximate sample =>
    change 3 + sample.encodedLength = (constructor 1 (Sample.binaryEncoding.encode sample ++ [])).length
    simp only [Sample.encodedLength_eq, constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil]
    omega
  | lipschitzViolation left right axis =>
    change 5 + left.encodedLength + right.encodedLength + natLength axis =
      (constructor 2 (Sample.binaryEncoding.encode left ++
        (Sample.binaryEncoding.encode right ++ (encodeNat axis ++ [])))).length
    simp only [Sample.encodedLength_eq, natLength_eq, constructor, encodeNat_two,
      List.length_append, List.length_cons, List.length_nil]
    omega

def Instance.measure (x : Instance) : Nat :=
  1 + x.circuit.inputs.length + x.circuit.measure + natLength x.mesh + x.epsilon.encodedLength +
    natLength x.lipschitz

theorem Instance.measure_le_encoding (x : Instance) :
    x.measure ≤ 2 * (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨circuit, weights, mesh, epsilon, lipschitz⟩
  have circuitBound := circuit.measure_le_size
  have width : circuit.inputs.length ≤ (Circuit.binaryEncoding.encode circuit).length := by
    rcases circuit with ⟨ports, gates, outputs⟩
    change ports.length ≤ (constructor 0 (unitPortsEncoding.encode ports ++ (gateListEncoding.encode gates ++
      (outputPortsEncoding.encode outputs ++ [])))).length
    simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil,
      BooleanCircuit.unitList_encode, BooleanCircuit.encodeUnitList_length]
    omega
  change 1 + circuit.inputs.length + circuit.measure + natLength mesh + epsilon.encodedLength + natLength lipschitz ≤
    2 * (constructor 0 (Circuit.binaryEncoding.encode circuit ++ (outputPortsEncoding.encode weights ++
      (encodeNat mesh ++ (Rational.binaryEncoding.encode epsilon ++ (encodeNat lipschitz ++ [])))))).length
  simp only [natLength_eq, Rational.encodedLength_eq, constructor, encodeNat_zero, List.length_append,
    List.length_cons, List.length_nil]
  omega

def Instance.cutoff (x : Instance) : Nat :=
  let width := x.measure
  let square := width * width
  10000 * square * square * square

theorem Instance.cutoff_eq (x : Instance) : x.cutoff = 10000 * x.measure^6 := by
  unfold Instance.cutoff
  ring

def check (input : Instance × Answer) : Bool :=
  let (x, answer) := input
  match answer with
  | .invalidInstance => !x.valid
  | .approximate sample =>
    x.valid && answer.encodedLength ≤ x.cutoff && sample.check x && approximate x sample
  | .lipschitzViolation left right axis =>
    x.valid && answer.encodedLength ≤ x.cutoff && left.check x && right.check x &&
      violatesLipschitz x left right axis

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

private theorem answer_length (x : Instance) (a : Answer) (accepted : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 640000 6).eval (Instance.binaryEncoding.encode x).length := by
  have measurePositive : 1 ≤ x.measure := by unfold Instance.measure; omega
  have localBound : a.encodedLength ≤ x.cutoff := by
    cases a with
    | invalidInstance =>
      rw [Instance.cutoff_eq]
      change 1 ≤ 10000 * x.measure^6
      have positive := Nat.one_le_pow 6 x.measure measurePositive
      omega
    | approximate sample =>
      exact of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp accepted).1).1).2)
    | lipschitzViolation left right axis =>
      exact of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1).1).2)
  rw [← Answer.encodedLength_eq]
  apply localBound.trans
  rw [Instance.cutoff_eq]
  let size := (Instance.binaryEncoding.encode x).length + 1
  change 10000 * x.measure^6 ≤ 640000 * size^6
  have bound : x.measure ≤ 2 * size := x.measure_le_encoding.trans (Nat.mul_le_mul_left 2 (Nat.le_succ _))
  calc
    _ ≤ 10000 * (2 * size)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = 640000 * size^6 := by ring

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨640000, 6⟩
  answer_length_le := answer_length

end TFNP.Brouwer
