import TFNP.Problems.OPDC

/-!
# Super-Unique-Tarski

A Boolean circuit represents a map on a succinct rectangular grid. Coordinates
use the same zero-based binary slots as OPDC. A solution is a fixed point, a
monotonicity violation, or a slice with an upward point that is not below a
downward point. A slice is specified by a mask of free coordinates and the two
points must agree on the fixed coordinates.

We also accept malformed circuits and grid points with out-of-range images as
violations, to account for the binary encoding of a map on the grid.

## References

John Fearnley and Rahul Savani, Definition 6 of
[Super Unique Tarski is in UEOPL](https://arxiv.org/abs/2411.05666v3).
-/

namespace TFNP.SuperUniqueTarski

open PTime PTime.Encoding

structure Instance where
  bounds : List Nat
  circuit : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | fixedPoint (point : Bits)
  | outsideGrid (point : Bits)
  | nonmonotone (lower upper : Bits)
  | nonunique (free : Bits) (upward downward : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

/-- Reuse OPDC's coordinate slots and point checker for the circuit's input grid. -/
def Instance.grid (x : Instance) : OPDC.Instance := ⟨x.bounds, x.circuit⟩

def Instance.valid (x : Instance) : Bool :=
  x.circuit.validSelfMap && x.circuit.inputWidth == x.bounds.length * x.grid.slotWidth

def pointCheck (x : Instance) (p : Bits) : Bool := OPDC.pointCheck x.grid p

def coordinate (x : Instance) (p : Bits) (i : Nat) : Nat :=
  LocalOpt.unsigned ((p.drop (i * x.grid.slotWidth)).take x.grid.slotWidth)

def below (x : Instance) (p q : Bits) : Bool :=
  (List.range x.bounds.length).all fun i => coordinate x p i ≤ coordinate x q i

def sameSlice (x : Instance) (free p q : Bits) : Bool :=
  (List.range x.bounds.length).all fun i =>
    (free[i]?.getD false) || (coordinate x p i == coordinate x q i)

def belowOn (x : Instance) (free p q : Bits) : Bool :=
  (List.range x.bounds.length).all fun i =>
    !(free[i]?.getD false) || decide (coordinate x p i ≤ coordinate x q i)

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .fixedPoint p) => x.valid && pointCheck x p && x.circuit.eval p == p
  | (x, .outsideGrid p) => x.valid && pointCheck x p && !pointCheck x (x.circuit.eval p)
  | (x, .nonmonotone p q) =>
      x.valid && pointCheck x p && pointCheck x q &&
        below x p q && !below x (x.circuit.eval p) (x.circuit.eval q)
  | (x, .nonunique free p q) =>
      x.valid && free.length == x.bounds.length && pointCheck x p && pointCheck x q &&
        sameSlice x free p q && !below x p q &&
        belowOn x free p (x.circuit.eval p) && belowOn x free (x.circuit.eval q) q

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

theorem slotWidth_pos (x : Instance) : 1 ≤ x.grid.slotWidth := by
  have step (ks : List Nat) (start : Nat) :
      start ≤ ks.foldl (fun w k => max w (LinearSystem.magnitudeWidth k).length) start := by
    induction ks generalizing start with
    | nil => exact le_rfl
    | cons _ _ ih => exact (Nat.le_max_left ..).trans (ih _)
  exact step x.bounds 1

theorem axes_le (x : Instance) (h : x.valid = true) :
    x.bounds.length ≤ x.circuit.inputWidth := by
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.2]
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.bounds.length (slotWidth_pos x)

private theorem input_width_le_size (x : Instance) :
    x.circuit.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨bounds, c⟩
  change c.inputWidth ≤ (constructor 0 (outputPortsEncoding.encode bounds ++
    (BooleanCircuit.binaryEncoding.encode c ++ []))).length
  have h := c.inputWidth_le_size
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 16 1).eval (Instance.binaryEncoding.encode x).length := by
  have limit := input_width_le_size x
  have tags : (digits 2).length = 2 ∧ (digits 3).length = 2 ∧ (digits 4).length = 3 := by
    simp [digits]
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.append_nil, List.length_cons, List.length_nil,
      TM.PolynomialBound.eval, pow_one]
    omega
  | fixedPoint p | outsideGrid p | nonmonotone p q | nonunique free p q =>
    simp only [IsSolution, check, pointCheck, OPDC.pointCheck, Instance.grid, Bool.and_eq_true,
      beq_iff_eq] at h
    have valid : x.valid = true := by tauto
    have axes := axes_le x valid
    first
    | change (constructor 1 (vertexEncoding.encode p ++ [])).length ≤ _
    | change (constructor 2 (vertexEncoding.encode p ++ [])).length ≤ _
    | change (constructor 3 (vertexEncoding.encode p ++ (vertexEncoding.encode q ++ []))).length ≤ _
    | change (constructor 4 (vertexEncoding.encode free ++ (vertexEncoding.encode p ++
        (vertexEncoding.encode q ++ [])))).length ≤ _
    simp only [constructor, encodeNat_length, encodeNat_one, BooleanCircuit.vertex_size,
      List.length_cons, List.length_append, List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨16, 1⟩
  answer_length_le := answer_length

end TFNP.SuperUniqueTarski
