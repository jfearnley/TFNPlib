import TFNP.Data.Circuit.RationalTrace.Basic
import TFNP.Problems.ContinuousLocalOpt.Grid

/-!
# Checking local optima and Lipschitz violations

The input gives scalar potential and three-coordinate update circuits on
the unit cube. Their returned values are clamped to the unit interval.
A witness carries the arithmetic evaluation traces needed for its test.
The checker uses exact rational arithmetic on the submitted values.

## References

The local-optimum and Lipschitz violation alternatives are those of
Daskalakis and Papadimitriou, [Continuous Local Search](https://people.csail.mit.edu/costis/CLS.pdf),
in the three-dimensional formulation of Fearnley, Goldberg, Hollender and
Savani, Definition 4 of [The Complexity of Gradient Descent](https://arxiv.org/pdf/2011.01929).
-/

namespace TFNP.ContinuousLocalOpt

open PTime.Encoding
open RationalCircuit (Circuit)

structure RationalPoint where
  x : Rational
  y : Rational
  z : Rational
  deriving Repr, DecidableEq, BinaryEncoding

def RationalPoint.coordinates (p : RationalPoint) : List Rational := [p.x, p.y, p.z]

def RationalPoint.toPoint (p : RationalPoint) : Point := fun i =>
  if i.val = 0 then p.x.toRat else if i.val = 1 then p.y.toRat else p.z.toRat

def inUnit (r : Rational) : Bool :=
  r.valid && Rational.zero.le r && r.le Rational.one

def RationalPoint.inCube (p : RationalPoint) : Bool :=
  inUnit p.x && inUnit p.y && inUnit p.z

def clamp (r : Rational) : Rational :=
  if r.le Rational.zero then Rational.zero
  else if Rational.one.le r then Rational.one
  else r

def squareRaw (r : Rational) : Rational := r.mulRaw r

def squaredDistanceRaw (p q : RationalPoint) : Rational :=
  let x := squareRaw (p.x.subRaw q.x)
  let y := squareRaw (p.y.subRaw q.y)
  let z := squareRaw (p.z.subRaw q.z)
  (x.addRaw y).addRaw z

structure InstanceData where
  potential : Circuit
  update : Circuit
  epsilon : Rational
  lipschitz : Rational
  deriving Repr, DecidableEq, BinaryEncoding

def InstanceData.valid (x : InstanceData) : Bool :=
  x.potential.valid && x.update.valid &&
    x.potential.inputs.length == 3 && x.potential.outputs.length == 1 &&
    x.update.inputs.length == 3 && x.update.outputs.length == 3 &&
    x.epsilon.valid && x.epsilon.numerator > 0 &&
    x.lipschitz.valid && x.lipschitz.numerator ≥ 0

def onOutput (c : Circuit) (trace : List Rational) (i : Nat) : Rational :=
  clamp (RationalCircuit.read trace (c.outputs[i]?.getD 0))

def InstanceData.potentialAt (x : InstanceData) (trace : List Rational) : Rational :=
  onOutput x.potential trace 0

def InstanceData.updateAt (x : InstanceData) (trace : List Rational) : RationalPoint :=
  ⟨onOutput x.update trace 0, onOutput x.update trace 1, onOutput x.update trace 2⟩

inductive AnswerData where
  | invalidInstance
  | optimum (point : RationalPoint) (potential update afterUpdate : List Rational)
  | potentialViolation (left right : RationalPoint) (leftValues rightValues : List Rational)
  | updateViolation (left right : RationalPoint) (leftValues rightValues : List Rational)
  deriving Repr, DecidableEq, BinaryEncoding

def checkPotential (x : InstanceData) (p : RationalPoint) (values : List Rational) : Bool :=
  RationalCircuit.checkTrace x.potential p.coordinates values

def checkUpdate (x : InstanceData) (p : RationalPoint) (values : List Rational) : Bool :=
  RationalCircuit.checkTrace x.update p.coordinates values

def check : InstanceData × AnswerData → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .optimum p pv up pu) =>
    x.valid && p.inCube && checkPotential x p pv && checkUpdate x p up &&
      checkPotential x (x.updateAt up) pu && ((x.potentialAt pv).subRaw x.epsilon).le (x.potentialAt pu)
  | (x, .potentialViolation p q pv qv) =>
    x.valid && p.inCube && q.inCube && checkPotential x p pv && checkPotential x q qv &&
      let delta := squareRaw ((x.potentialAt pv).subRaw (x.potentialAt qv))
      let distance := (squareRaw x.lipschitz).mulRaw (squaredDistanceRaw p q)
      !(delta.le distance)
  | (x, .updateViolation p q pv qv) =>
    x.valid && p.inCube && q.inCube && checkUpdate x p pv && checkUpdate x q qv &&
      let delta := squaredDistanceRaw (x.updateAt pv) (x.updateAt qv)
      let distance := (squareRaw x.lipschitz).mulRaw (squaredDistanceRaw p q)
      !(delta.le distance)

end TFNP.ContinuousLocalOpt
