import TFNP.Core.Problem
import TFNP.Data.Circuit.RationalTrace.Basic
import TFNP.Data.ListEncodingSize
import TFNP.Data.RationalSize

/-!
# Exact KKT points of box-constrained quadratic programs

Minimize a rational quadratic polynomial over the unit box. The linear
coefficient list fixes the dimension. Each quadratic term stores two
variable indices and its coefficient, and repeated terms are added.
A point is a solution when its partial derivatives have the required
signs at the ends of each coordinate interval and vanish in its interior.
Malformed inputs have a separate violation answer.

## Reference

Fearnley, Goldberg, Hollender and Savani, Definition 1 of
[The Complexity of Computing KKT Solutions of Quadratic Programs](https://arxiv.org/html/2311.13738v2#S2).
-/

namespace TFNP.QuadraticKKT

open PTime PTime.Encoding
open RationalCircuit (read)

structure Monomial where
  left : Nat
  right : Nat
  coefficient : Rational
  deriving Repr, DecidableEq, BinaryEncoding

structure Instance where
  linear : List Rational
  quadratic : List Monomial
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | point (coordinates : List Rational)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding pointEncoding : List Rational
ptime_encoding monomialListEncoding : List Monomial
ptime_encoding checkInputEncoding : Instance × Answer

def Instance.valid (g : Instance) : Bool :=
  g.linear.all Rational.valid &&
    g.quadratic.all fun t =>
      t.left < g.linear.length && t.right < g.linear.length && t.coefficient.valid

def Monomial.partial (t : Monomial) (p : List Rational) (i : Nat) : Rational :=
  let left := if t.left == i then t.coefficient.mulRaw (read p t.right) else Rational.zero
  let right := if t.right == i then t.coefficient.mulRaw (read p t.left) else Rational.zero
  left.addRaw right

def Instance.partial (g : Instance) (p : List Rational) (i : Nat) : Rational :=
  g.quadratic.foldl (fun acc t => acc.addRaw (t.partial p i)) (read g.linear i)

def checkCoordinate (p derivative : Rational) : Bool :=
  p.valid && Rational.zero.le p && p.le Rational.one &&
    (p.le Rational.zero || derivative.le Rational.zero) &&
    (Rational.one.le p || Rational.zero.le derivative)

def pointSize (p : List Rational) : Nat := listEncodingSize Rational.encodedLength p

def Monomial.encodedLength (t : Monomial) : Nat :=
  3 + 2 * Rational.bitCount t.left + 2 * Rational.bitCount t.right + t.coefficient.encodedLength

def Instance.encodedLength (g : Instance) : Nat :=
  1 + pointSize g.linear + listEncodingSize Monomial.encodedLength g.quadratic

def Answer.encodedLength : Answer → Nat
  | .invalidInstance => 1
  | .point p => 3 + pointSize p

def answerBound : TM.PolynomialBound := ⟨1000000000000, 32⟩

def Instance.cutoff (g : Instance) : Nat :=
  let n := g.encodedLength + 1
  let n2 := n * n
  let n4 := n2 * n2
  let n8 := n4 * n4
  let n16 := n8 * n8
  1000000000000 * (n16 * n16)

def check : Instance × Answer → Bool
  | (g, .invalidInstance) => !g.valid
  | (g, .point p) =>
    g.valid && p.length == g.linear.length &&
      (List.range p.length).all (fun i => checkCoordinate (read p i) (g.partial p i)) &&
      (Answer.point p).encodedLength ≤ g.cutoff

def IsSolution (g : Instance) (a : Answer) : Prop := check (g, a) = true

theorem pointSize_eq (p : List Rational) : pointSize p = (pointEncoding.encode p).length :=
  listEncodingSize_eq _ Rational.binaryEncoding.encode pointEncoding.encode
    Rational.encodedLength_eq rfl (fun _ _ => rfl) p

theorem Monomial.encodedLength_eq (t : Monomial) :
    t.encodedLength = (Monomial.binaryEncoding.encode t).length := by
  rcases t with ⟨left, right, coefficient⟩
  change 3 + 2 * Rational.bitCount left + 2 * Rational.bitCount right + coefficient.encodedLength =
    (constructor 0 (encodeNat left ++ (encodeNat right ++
      (Rational.binaryEncoding.encode coefficient ++ [])))).length
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil,
    Rational.bitCount_eq, encodeNat_length, Rational.encodedLength_eq]
  omega

theorem Instance.encodedLength_eq (g : Instance) :
    g.encodedLength = (Instance.binaryEncoding.encode g).length := by
  rcases g with ⟨linear, quadratic⟩
  change 1 + pointSize linear + listEncodingSize Monomial.encodedLength quadratic =
    (constructor 0 (pointEncoding.encode linear ++ (monomialListEncoding.encode quadratic ++ []))).length
  rw [pointSize_eq, listEncodingSize_eq _ Monomial.binaryEncoding.encode monomialListEncoding.encode
    Monomial.encodedLength_eq rfl (fun _ _ => rfl) quadratic]
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil]
  omega

theorem Answer.encodedLength_eq (a : Answer) :
    a.encodedLength = (Answer.binaryEncoding.encode a).length := by
  cases a with
  | invalidInstance =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | point p =>
    change 3 + pointSize p = (constructor 1 (pointEncoding.encode p ++ [])).length
    simp only [pointSize_eq, constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil]
    omega

theorem Instance.cutoff_eq (g : Instance) :
    g.cutoff = answerBound.eval (Instance.binaryEncoding.encode g).length := by
  rw [← g.encodedLength_eq]
  unfold cutoff answerBound TM.PolynomialBound.eval
  ring

private theorem answer_length (g : Instance) (a : Answer) (h : IsSolution g a) :
    (Answer.binaryEncoding.encode a).length ≤ answerBound.eval (Instance.binaryEncoding.encode g).length := by
  rw [← g.cutoff_eq, ← a.encodedLength_eq]
  cases a with
  | invalidInstance =>
    change 0 < g.cutoff
    unfold Instance.cutoff
    positivity
  | point p =>
    simp only [IsSolution, check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := answerBound
  answer_length_le := answer_length

end TFNP.QuadraticKKT
