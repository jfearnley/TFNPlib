import TFNP.Data.Circuit.BooleanEvaluation
import TFNP.Data.Circuit.Unsigned
import TFNP.Data.BinaryMagnitude

/-!
# One-Permutation Discrete Contraction

The grid is a product of intervals `[0, kᵢ]`. A circuit gives one direction
per coordinate. An `i`-slice fixes the coordinates after `i`. Answers are a
full fixed point, two fixed points of one slice, an inward-facing adjacent
pair of fixed points of lower slices, or an outward direction at the grid
boundary from a fixed point of a lower slice.

## References

Fearnley, Gordon, Mehta and Savani, Definition 14 of
[Unique End of Potential Line](https://arxiv.org/pdf/1811.03841v1#page=20).
-/

namespace TFNP.OPDC

open PTime PTime.Encoding
open LocalOpt (unsigned)
open LinearSystem (magnitudeWidth)

structure Instance where
  bounds : List Nat
  directions : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Direction where
  | stay | down | up
  deriving Repr, DecidableEq, BEq

inductive Answer where
  | invalidInstance
  | fixedPoint (point : Bits)
  | duplicate (slice : List Unit) (left right : Bits)
  | opposing (slice : List Unit) (lower upper : Bits)
  | outward (slice : List Unit) (point : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

def Instance.slotWidth (x : Instance) : Nat :=
  x.bounds.foldl (fun w k => max w (magnitudeWidth k).length) 1

def Instance.valid (x : Instance) : Bool :=
  x.directions.valid && x.directions.inputWidth == x.bounds.length * x.slotWidth &&
    x.directions.outputWidth == 2 * x.bounds.length

def coordinates (x : Instance) (point : Bits) : List Nat :=
  (List.range x.bounds.length).map fun i => unsigned ((point.drop (i * x.slotWidth)).take x.slotWidth)

def pointCheck (x : Instance) (point : Bits) : Bool :=
  point.length == x.directions.inputWidth && ((coordinates x point).zip x.bounds).all fun (v, k) => v ≤ k

def directionAt (directions : Bits) (axis : Nat) : Direction :=
  let low := directions[2 * axis]?.getD false
  let high := directions[2 * axis + 1]?.getD false
  if low == high then .stay else if low then .down else .up

def fixedPrefix (directions : Bits) (width : Nat) : Bool :=
  (List.range width).all fun i => directionAt directions i == .stay

def sliceCheck (x : Instance) (slice : List Unit) : Bool :=
  0 < slice.length && slice.length ≤ x.bounds.length

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .fixedPoint p) =>
      x.valid && pointCheck x p && fixedPrefix (x.directions.eval p) x.bounds.length
  | (x, .duplicate slice p q) =>
      x.valid && sliceCheck x slice && pointCheck x p && pointCheck x q && p != q &&
        (coordinates x p).drop slice.length == (coordinates x q).drop slice.length &&
        fixedPrefix (x.directions.eval p) slice.length && fixedPrefix (x.directions.eval q) slice.length
  | (x, .opposing slice p q) =>
      let i := slice.length - 1
      let pCoords := coordinates x p
      let qCoords := coordinates x q
      let pDirections := x.directions.eval p
      let qDirections := x.directions.eval q
      x.valid && sliceCheck x slice && pointCheck x p && pointCheck x q &&
        pCoords.drop slice.length == qCoords.drop slice.length &&
        qCoords[i]?.getD 0 == pCoords[i]?.getD 0 + 1 &&
        fixedPrefix pDirections i && fixedPrefix qDirections i &&
        directionAt pDirections i == .up && directionAt qDirections i == .down
  | (x, .outward slice p) =>
      let i := slice.length - 1
      let k := x.bounds[i]?.getD 0
      let v := (coordinates x p)[i]?.getD 0
      let directions := x.directions.eval p
      x.valid && sliceCheck x slice && pointCheck x p && fixedPrefix directions i &&
        ((v == 0 && directionAt directions i == .down) || (v == k && directionAt directions i == .up))

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

private theorem size_le (x : Instance) : x.directions.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨bounds, c⟩
  change c.inputWidth ≤ (constructor 0 (outputPortsEncoding.encode bounds ++
    (BooleanCircuit.binaryEncoding.encode c ++ []))).length
  have h := c.inputWidth_le_size
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem axes_le (x : Instance) (h : x.valid = true) :
    x.bounds.length ≤ x.directions.inputWidth := by
  have slots (ks : List Nat) (start : Nat) :
      start ≤ ks.foldl (fun w k => max w (magnitudeWidth k).length) start := by
    induction ks generalizing start with
    | nil => exact le_rfl
    | cons _ _ ih => exact (Nat.le_max_left ..).trans (ih _)
  have positive : 1 ≤ x.slotWidth := slots _ _
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.2]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.bounds.length positive

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 16 1).eval (Instance.binaryEncoding.encode x).length := by
  have limit := size_le x
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.append_nil, List.length_cons, List.length_nil,
      TM.PolynomialBound.eval, pow_one]
    omega
  | fixedPoint p =>
    simp only [IsSolution, check, pointCheck, Bool.and_eq_true, beq_iff_eq] at h
    change (constructor 1 (vertexEncoding.encode p ++ [])).length ≤ _
    simp only [constructor, encodeNat_one, List.length_cons, List.length_append, List.length_nil,
      BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega
  | duplicate slice p q | opposing slice p q | outward slice p =>
    simp only [IsSolution, check, sliceCheck, pointCheck, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    have valid : x.valid = true := by tauto
    have axes := axes_le x valid
    first
    | change (constructor 2 (unitPortsEncoding.encode slice ++ (vertexEncoding.encode p ++
        (vertexEncoding.encode q ++ [])))).length ≤ _
    | change (constructor 3 (unitPortsEncoding.encode slice ++ (vertexEncoding.encode p ++
        (vertexEncoding.encode q ++ [])))).length ≤ _
    | change (constructor 4 (unitPortsEncoding.encode slice ++ (vertexEncoding.encode p ++ []))).length ≤ _
    simp only [constructor, encodeNat_length, BooleanCircuit.unitList_encode,
      BooleanCircuit.encodeUnitList_length, BooleanCircuit.vertex_size, List.length_append,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    have tags : (PTime.Encoding.digits 2).length = 2 ∧ (PTime.Encoding.digits 3).length = 2 ∧
      (PTime.Encoding.digits 4).length = 3 := by simp [PTime.Encoding.digits]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨16, 1⟩
  answer_length_le := answer_length

end TFNP.OPDC
