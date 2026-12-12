import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ClippedCircuit

/-!
# Sparse coefficients for one quadratic gate penalty

Use the expanded penalty to generate the monomials of the rational
quadratic directly. The constant term has no effect on the solution
relation and is discarded by the compiler.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open PTime.Encoding

structure GateVariables where
  output : Nat
  upper : Nat
  lower : Nat
  deriving BinaryEncoding

structure QuadraticTerms where
  linear : List (Nat × Rational)
  quadratic : List Monomial
  deriving BinaryEncoding

def QuadraticTerms.value (q : QuadraticTerms) (x : Nat → Rat) : Rat :=
  (q.linear.map fun (i, a) => a.toRat*x i).sum +
    (q.quadratic.map fun t => t.coefficient.toRat*x t.left*x t.right).sum

private def two : Rational := ⟨2,1⟩

/-- One gate contributes a fixed number of terms. Keep repeated variables
as repeated monomials, matching the representation of QuadraticKKT. -/
def gateTerms (g : AffineGate) (v : GateVariables) (k : Rational) : QuadraticTerms :=
  let a := g.leftWeight
  let b := g.rightWeight
  let c := g.bias
  let r := g.left
  let s := g.right
  let y := v.output
  let u := v.upper
  let w := v.lower
  let doubleK := two.mulRaw k
  let squareK := k.mulRaw k
  ⟨[(y,(two.mulRaw c).negate), (r,(two.mulRaw c).mulRaw a), (s,(two.mulRaw c).mulRaw b),
      (u,doubleK.mulRaw (Rational.one.subRaw c)), (w,doubleK.mulRaw c)],
    [⟨y,y,Rational.one⟩, ⟨r,r,a.mulRaw a⟩, ⟨s,s,b.mulRaw b⟩, ⟨y,r,(two.mulRaw a).negate⟩,
      ⟨y,s,(two.mulRaw b).negate⟩, ⟨r,s,(two.mulRaw a).mulRaw b⟩,
      ⟨u,u,squareK⟩, ⟨w,w,squareK⟩,
      ⟨u,r,(doubleK.mulRaw a).negate⟩, ⟨u,s,(doubleK.mulRaw b).negate⟩,
      ⟨w,r,doubleK.mulRaw a⟩, ⟨w,s,doubleK.mulRaw b⟩]⟩

theorem gateTerms_value (g : AffineGate) (v : GateVariables) (k : Rational) (x : Nat → Rat)
    (bias : 0 < g.bias.denominator) :
    (gateTerms g v k).value x + g.bias.toRat^2 =
      gatePenalty k.toRat (g.value x 0) (x v.output) (x v.upper) (x v.lower) := by
  have twoEq : two.toRat = 2 := by decide
  have onePositive : 0 < Rational.one.denominator := by decide
  simp only [gateTerms, QuadraticTerms.value, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rational.mulRaw_toRat, Rational.negate_toRat,
    Rational.subRaw_toRat onePositive bias, Rational.toRat_one, twoEq,
    AffineGate.value, AffineGate.linear, gatePenalty]
  ring

def QuadraticTerms.canonicalize (q : QuadraticTerms) : QuadraticTerms :=
  ⟨q.linear.map fun t => (t.1, t.2.normalize),
    q.quadratic.map fun t => {t with coefficient := t.coefficient.normalize}⟩

theorem QuadraticTerms.canonicalize_value (q : QuadraticTerms) (x : Nat → Rat) :
    q.canonicalize.value x = q.value x := by
  simp only [canonicalize, value, List.map_map, Function.comp_def, Rational.normalize_toRat]

end TFNP.QuadraticKKT.Backpropagation
