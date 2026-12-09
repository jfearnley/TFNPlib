import TFNP.Data.Circuit.RationalTrace.Measure
import TFNP.Data.Circuit.RationalTrace.Weight
import TFNP.Problems.ContinuousLocalOpt.Model

/-!
# Bounded continuous local optimization

Instances supply the two arithmetic circuits and their multiplication
weights. Answers use the trace and witness formats of the continuous
model. The solution relation checks a polynomial bound on the encoded
answer before running the arithmetic checks.

The model, finite-grid argument, and precision lemmas are in the
ContinuousLocalOpt and RationalTrace submodules.
-/

namespace TFNP.ContinuousLocalOpt

open PTime PTime.Encoding RationalCircuit

structure Instance where
  data : InstanceData
  potentialWeights : List Nat
  updateWeights : List Nat
  deriving Repr, DecidableEq, BinaryEncoding

abbrev Answer := AnswerData

ptime_encoding rationalListEncoding : List Rational
ptime_encoding checkInputEncoding : Instance × Answer

def Instance.valid (x : Instance) : Bool :=
  x.data.valid && x.data.potential.checkWeights x.potentialWeights &&
    x.data.update.checkWeights x.updateWeights

def Instance.sizeMeasure (x : Instance) : Nat :=
  1 + x.data.potential.measure + x.data.update.measure +
    x.data.epsilon.encodedLength + x.data.lipschitz.encodedLength

theorem Instance.sizeMeasure_le_encoding (x : Instance) :
    x.sizeMeasure ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨⟨potential, update, epsilon, lipschitz⟩, pw, uw⟩
  have p := potential.measure_le_size
  have u := update.measure_le_size
  change 1 + potential.measure + update.measure + epsilon.encodedLength + lipschitz.encodedLength ≤
    (constructor 0 (constructor 0 (Circuit.binaryEncoding.encode potential ++
      (Circuit.binaryEncoding.encode update ++ (Rational.binaryEncoding.encode epsilon ++
        (Rational.binaryEncoding.encode lipschitz ++ [])))) ++
      (outputPortsEncoding.encode pw ++ (outputPortsEncoding.encode uw ++ [])))).length
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil,
    Rational.encodedLength_eq]
  omega

def RationalPoint.encodedLength (p : RationalPoint) : Nat :=
  1 + p.x.encodedLength + p.y.encodedLength + p.z.encodedLength

theorem RationalPoint.encodedLength_eq (p : RationalPoint) :
    p.encodedLength = (RationalPoint.binaryEncoding.encode p).length := by
  rcases p with ⟨x,y,z⟩
  change 1 + x.encodedLength + y.encodedLength + z.encodedLength =
    (constructor 0 (Rational.binaryEncoding.encode x ++
      (Rational.binaryEncoding.encode y ++ (Rational.binaryEncoding.encode z ++ [])))).length
  simp only [Rational.encodedLength_eq, constructor, List.length_append, encodeNat_zero,
    List.length_cons, List.length_nil]
  omega

def rationalListLength (values : List Rational) : Nat :=
  values.foldl (fun n r => n + (3 + r.encodedLength)) 1

theorem rationalListLength_eq (values : List Rational) :
    rationalListLength values = (rationalListEncoding.encode values).length := by
  have lengths (initial : Nat) :
      values.foldl (fun n r => n + (3 + r.encodedLength)) (initial + 1) =
        initial + (rationalListEncoding.encode values).length := by
    induction values generalizing initial with
    | nil =>
      change initial + 1 = initial + (constructor 0 []).length
      simp [constructor, encodeNat_zero]
    | cons r values ih =>
      change values.foldl (fun n r => n + (3 + r.encodedLength)) (initial + 1 + (3 + r.encodedLength)) =
        initial + (constructor 1
          (Rational.binaryEncoding.encode r ++ (rationalListEncoding.encode values ++ []))).length
      rw [show initial + 1 + (3 + r.encodedLength) = initial + (3 + r.encodedLength) + 1 by omega, ih]
      simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil,
        Rational.encodedLength_eq]
      omega
  simpa only [Nat.zero_add, rationalListLength] using lengths 0

def AnswerData.encodedLength : AnswerData → Nat
  | .invalidInstance => 1
  | .optimum p v f vf => 3 + p.encodedLength + rationalListLength v +
      rationalListLength f + rationalListLength vf
  | .potentialViolation p q vp vq | .updateViolation p q vp vq =>
    5 + p.encodedLength + q.encodedLength + rationalListLength vp + rationalListLength vq

theorem AnswerData.encodedLength_eq (a : AnswerData) :
    a.encodedLength = (AnswerData.binaryEncoding.encode a).length := by
  have tag3 : (encodeNat 3).length = 5 := by simp [encodeNat, digits, frame]
  cases a with
  | invalidInstance =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | optimum p v f vf =>
    change 3 + p.encodedLength + rationalListLength v + rationalListLength f + rationalListLength vf =
      (constructor 1 (RationalPoint.binaryEncoding.encode p ++ (rationalListEncoding.encode v ++
        (rationalListEncoding.encode f ++ (rationalListEncoding.encode vf ++ []))))).length
    simp only [RationalPoint.encodedLength_eq, rationalListLength_eq, constructor, encodeNat_one,
      List.length_append, List.length_cons, List.length_nil]
    omega
  | potentialViolation p q vp vq =>
    change 5 + p.encodedLength + q.encodedLength + rationalListLength vp + rationalListLength vq =
      (constructor 2 (RationalPoint.binaryEncoding.encode p ++
        (RationalPoint.binaryEncoding.encode q ++ (rationalListEncoding.encode vp ++
          (rationalListEncoding.encode vq ++ []))))).length
    simp only [RationalPoint.encodedLength_eq, rationalListLength_eq, constructor, encodeNat_two,
      List.length_append, List.length_cons, List.length_nil]
    omega
  | updateViolation p q vp vq =>
    change 5 + p.encodedLength + q.encodedLength + rationalListLength vp + rationalListLength vq =
      (constructor 3 (RationalPoint.binaryEncoding.encode p ++
        (RationalPoint.binaryEncoding.encode q ++ (rationalListEncoding.encode vp ++
          (rationalListEncoding.encode vq ++ []))))).length
    simp only [RationalPoint.encodedLength_eq, rationalListLength_eq, constructor, tag3,
      List.length_append, List.length_nil]
    omega

def Instance.cutoff (x : Instance) : Nat :=
  let n := x.sizeMeasure
  let square := n * n
  let fourth := square * square
  25000 * (fourth * fourth * fourth)

theorem one_le_measure (x : Instance) : 1 ≤ x.sizeMeasure := by unfold Instance.sizeMeasure; omega

def checkBounded (data : Instance × Answer) : Bool :=
  match data.2 with
  | .invalidInstance => !data.1.valid
  | .optimum .. | .potentialViolation .. | .updateViolation .. =>
    data.1.valid && data.2.encodedLength ≤ data.1.cutoff && check (data.1.data, data.2)

def IsSolution (x : Instance) (a : Answer) : Prop := checkBounded (x, a) = true

private theorem answer_length (x : Instance) (a : Answer) (good : IsSolution x a) :
    (AnswerData.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 25000 12).eval (Instance.binaryEncoding.encode x).length := by
  have pos := one_le_measure x
  have fixed : x.cutoff = 25000 * x.sizeMeasure^12 := by unfold Instance.cutoff; ring
  have localBound : a.encodedLength ≤ x.cutoff := by
    cases a with
    | invalidInstance =>
      change 1 ≤ x.cutoff
      rw [fixed]
      have upper := Nat.one_le_pow 12 x.sizeMeasure pos
      omega
    | optimum _ _ _ _ =>
      simp only [IsSolution, checkBounded, Bool.and_eq_true, decide_eq_true_eq] at good
      exact good.1.2
    | potentialViolation _ _ _ _ =>
      simp only [IsSolution, checkBounded, Bool.and_eq_true, decide_eq_true_eq] at good
      exact good.1.2
    | updateViolation _ _ _ _ =>
      simp only [IsSolution, checkBounded, Bool.and_eq_true, decide_eq_true_eq] at good
      exact good.1.2
  rw [← AnswerData.encodedLength_eq]
  apply localBound.trans
  rw [fixed]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (x.sizeMeasure_le_encoding.trans (Nat.le_succ _)) _)

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := AnswerData.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨25000, 12⟩
  answer_length_le := answer_length

end TFNP.ContinuousLocalOpt
