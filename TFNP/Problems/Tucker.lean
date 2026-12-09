import TFNP.Data.Circuit.BooleanEvaluation
import TFNP.Data.Circuit.Unsigned
import TFNP.Data.BinaryMagnitude
import TFNP.Data.ListEncodingSize

/-!
# Tucker search on a succinct rectangular grid

The instance supplies coordinate bounds and a Boolean labeling circuit.
Answers give an adjacent pair with opposite labels or a boundary pair
that violates antipodality. The two-dimensional version uses a square.
Strong Tucker labels are sign vectors. Its answer is a cluster of
nearby points whose labels include both signs in every coordinate.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Definitions 2 and 3 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011).
-/

namespace TFNP.Tucker

open PTime PTime.Encoding
open LocalOpt (unsigned)
open LinearSystem (magnitudeWidth)

inductive Variant where
  | grid
  | square
  | strong
  | strongSquare
  deriving Repr, DecidableEq, BEq, BinaryEncoding

def Variant.usesSquare : Variant → Bool
  | .square | .strongSquare => true
  | _ => false

def Variant.usesSigns : Variant → Bool
  | .strong | .strongSquare => true
  | _ => false

structure Instance where
  bounds : List Nat
  labeling : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | boundaryViolation (point opposite : Bits)
  | complementary (left right : Bits)
  | signCluster (points : List Bits)
  deriving Repr, DecidableEq, BinaryEncoding

def Instance.slotWidth (x : Instance) : Nat :=
  x.bounds.foldl (fun width k => max width (magnitudeWidth k).length) 1

def Instance.valid (x : Instance) (variant : Variant) : Bool :=
  !x.bounds.isEmpty && x.bounds.all (fun k => k > 0) &&
    (!variant.usesSquare || (x.bounds.length == 2 && x.bounds[0]? == x.bounds[1]?)) &&
    x.labeling.valid && x.labeling.inputWidth == x.bounds.length * x.slotWidth &&
    x.labeling.outputWidth == x.bounds.length

def coordinates (x : Instance) (p : Bits) : List Nat :=
  (List.range x.bounds.length).map fun i => unsigned ((p.drop (i * x.slotWidth)).take x.slotWidth)

def pointValid (x : Instance) (p : Bits) : Bool :=
  p.length == x.labeling.inputWidth && ((coordinates x p).zip x.bounds).all fun (v, k) => v ≤ k

def near (x : Instance) (p q : Bits) : Bool :=
  ((coordinates x p).zip (coordinates x q)).all fun (a, b) => a ≤ b + 1 && b ≤ a + 1

def antipodalPair (x : Instance) (p q : Bits) : Bool :=
  let left := coordinates x p
  let right := coordinates x q
  ((left.zip right).zip x.bounds).all (fun ((a, b), k) => a + b == k) &&
    (left.zip x.bounds).any fun (a, k) => a == 0 || a == k

def labelIndex (axes : Nat) (label : Bits) : Nat :=
  unsigned (label.tail.map fun b => b != label.headD false) % axes

def oppositeLabels (x : Instance) (variant : Variant) (p q : Bits) : Bool :=
  let a := x.labeling.eval p
  let b := x.labeling.eval q
  if variant.usesSigns then a.map Bool.not == b
  else a.headD false != b.headD false && labelIndex x.bounds.length a == labelIndex x.bounds.length b

def coversSigns (x : Instance) (points : List Bits) : Bool :=
  let words := points.map x.labeling.eval
  (List.range x.bounds.length).all fun i =>
    words.any (fun bits => bits[i]?.getD false) && words.any (fun bits => !(bits[i]?.getD false))

def Answer.encodedLength : Answer → Nat
  | .invalidInstance => 1
  | .boundaryViolation p q => 3 + (4 * p.length + 1) + (4 * q.length + 1)
  | .complementary p q => 5 + (4 * p.length + 1) + (4 * q.length + 1)
  | .signCluster points => 5 + listEncodingSize (fun p => 4 * p.length + 1) points

ptime_encoding clusterEncoding : List Bits

theorem Answer.encodedLength_eq (a : Answer) : a.encodedLength = (Answer.binaryEncoding.encode a).length := by
  have tag3 : (encodeNat 3).length = 5 := by simp [encodeNat, digits, frame]
  cases a with
  | invalidInstance =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | boundaryViolation p q | complementary p q =>
    first
    | change _ = (constructor 1 (vertexEncoding.encode p ++ (vertexEncoding.encode q ++ []))).length
    | change _ = (constructor 2 (vertexEncoding.encode p ++ (vertexEncoding.encode q ++ []))).length
    simp [Answer.encodedLength, constructor, encodeNat_one, encodeNat_two, BooleanCircuit.vertex_size]
    omega
  | signCluster points =>
    have size : listEncodingSize (fun p : Bits => 4 * p.length + 1) points =
        (clusterEncoding.encode points).length :=
      listEncodingSize_eq _ vertexEncoding.encode clusterEncoding.encode
        (fun p => (BooleanCircuit.vertex_size p).symm) rfl (fun _ _ => rfl) points
    change 5 + listEncodingSize (fun p : Bits => 4 * p.length + 1) points =
      (constructor 3 (clusterEncoding.encode points ++ [])).length
    simp only [size, constructor, tag3, List.length_append, List.length_nil]
    omega

def Instance.cutoff (x : Instance) : Nat :=
  let width := x.labeling.inputWidth + 1
  16 * (width * width)

def checkWith (variant : Variant) : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid variant
  | (x, .boundaryViolation p q) =>
      x.valid variant && (Answer.boundaryViolation p q).encodedLength ≤ x.cutoff &&
        pointValid x p && pointValid x q && antipodalPair x p q && !(oppositeLabels x variant p q)
  | (x, .complementary p q) =>
      x.valid variant && (Answer.complementary p q).encodedLength ≤ x.cutoff &&
        !variant.usesSigns && pointValid x p && pointValid x q && near x p q && oppositeLabels x variant p q
  | (x, .signCluster points) =>
      x.valid variant && (Answer.signCluster points).encodedLength ≤ x.cutoff &&
        variant.usesSigns && points.length == x.bounds.length && points.all (pointValid x) &&
        points.all (fun p => points.all (near x p)) && coversSigns x points

def IsSolution (variant : Variant) (x : Instance) (a : Answer) : Prop := checkWith variant (x, a) = true

private theorem size_le (x : Instance) : x.labeling.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨bounds, c⟩
  change c.inputWidth ≤ (constructor 0 (outputPortsEncoding.encode bounds ++
    (BooleanCircuit.binaryEncoding.encode c ++ []))).length
  have h := c.inputWidth_le_size
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem answer_length (variant : Variant) (x : Instance) (a : Answer) (h : IsSolution variant x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 16 2).eval (Instance.binaryEncoding.encode x).length := by
  have fit : a.encodedLength ≤ x.cutoff := by
    cases a with
    | invalidInstance =>
      change 1 ≤ 16 * ((x.labeling.inputWidth + 1) * (x.labeling.inputWidth + 1))
      exact Nat.succ_le_of_lt (by positivity)
    | boundaryViolation p q | complementary p q | signCluster points =>
      simp only [IsSolution, checkWith, Bool.and_eq_true, decide_eq_true_eq] at h
      tauto
  rw [← a.encodedLength_eq]
  apply fit.trans
  simp only [Instance.cutoff, TM.PolynomialBound.eval, pow_two]
  exact Nat.mul_le_mul_left 16 (Nat.mul_le_mul (Nat.succ_le_succ (size_le x)) (Nat.succ_le_succ (size_le x)))

def problem (variant : Variant) : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution variant
  answerBound := ⟨16, 2⟩
  answer_length_le := answer_length variant

end TFNP.Tucker
