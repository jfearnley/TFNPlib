import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram
import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyVertex

/-!
# Sperner search on a succinct Kuhn triangulation

An instance gives the dimension, binary side length and a Boolean labeling
circuit. The circuit receives the integer barycentric weights of a vertex
in fixed-width slots. Color zero corresponds to the remaining slack and
the other colors correspond to coordinates in reverse order. A boundary
override replaces any proposed label whose weight is zero, including an
out-of-range label. A witness specifies one full-dimensional Kuhn simplex
containing all colors.

## References

Kuhn, [Simplicial approximation of fixed points](https://pmc.ncbi.nlm.nih.gov/articles/PMC225246/),
uses a labeled triangulation to find a fully labeled simplex. The Boolean
label circuit and fixed-width slots give a succinct search formulation.
-/

namespace TFNP.KuhnSperner

open PTime PTime.Encoding Kuhn LinearSystem

structure Instance where
  axes : List Unit
  side : Nat
  labelCircuit : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | panchromatic (key : GridKey)
  deriving Repr, DecidableEq, BinaryEncoding

def Instance.slots (x : Instance) : List Unit := magnitudeWidth x.side ++ x.axes ++ [()]

def Instance.valid (x : Instance) : Bool :=
  !x.axes.isEmpty && x.side > 0 && x.labelCircuit.valid &&
    x.labelCircuit.inputWidth == x.axes.length * x.slots.length

def supports (input : List Nat × Nat × Nat) : Bool :=
  let (weights, side, label) := input
  if label == 0 then weights.sum < side
  else label ≤ weights.length && 0 < weights[weights.length - label]?.getD 0

def boundaryColor (input : List Nat × Nat × Nat) : Nat :=
  let (weights, side, proposed) := input
  if supports (weights, side, proposed) then proposed
  else ((List.range (weights.length + 1)).find? fun label => supports (weights, side, label)).getD 0

def color (input : Instance × List Nat) : Nat :=
  let (x, weights) := input
  let proposed := readSlot (x.labelCircuit.eval (writeSlots (x.slots, weights)))
  boundaryColor (weights, x.side, proposed)

def simplexColors (x : Instance) (key : GridKey) : List Nat :=
  (List.range (key.origin.length + 1)).map fun k => color (x, keyVertexWeights (key.origin, key.order, k))

def simplexCheck (x : Instance) (key : GridKey) : Bool :=
  key.origin.length == x.axes.length && GridKey.check (key, x.axes.length, x.side) &&
    let colors := simplexColors x key
    (List.range (x.axes.length + 1)).all colors.contains

private def natLength (n : Nat) : Nat := 2 * Rational.bitCount n + 1

private theorem natLength_eq (n : Nat) : natLength n = (encodeNat n).length := by
  rw [natLength, Rational.bitCount_eq, encodeNat_length]

private def natListLength (values : List Nat) : Nat :=
  values.foldl (fun size n => size + 3 + natLength n) 1

private theorem natListLength_eq (values : List Nat) :
    natListLength values = (outputPortsEncoding.encode values).length := by
  have balance (start : Nat) : values.foldl (fun size n => size + 3 + natLength n) (start + 1) =
      start + (outputPortsEncoding.encode values).length := by
    induction values generalizing start with
    | nil => change start + 1 = start + (constructor 0 []).length; simp [constructor, encodeNat_zero]
    | cons n rest ih =>
      change rest.foldl (fun size n => size + 3 + natLength n) (start + 1 + 3 + natLength n) =
        start + (constructor 1 (encodeNat n ++ (outputPortsEncoding.encode rest ++ []))).length
      rw [show start + 1 + 3 + natLength n = (start + 3 + natLength n) + 1 by omega, ih]
      simp only [natLength_eq, constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil]
      omega
  simpa only [natListLength, Nat.zero_add] using balance 0

def Answer.encodedLength : Answer → Nat
  | .invalidInstance => 1
  | .panchromatic key => 4 + natListLength key.origin + natListLength key.order

theorem Answer.encodedLength_eq (a : Answer) :
    a.encodedLength = (Answer.binaryEncoding.encode a).length := by
  cases a with
  | invalidInstance =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | panchromatic key =>
    change 4 + natListLength key.origin + natListLength key.order =
      (constructor 1 (constructor 0 (outputPortsEncoding.encode key.origin ++
        (outputPortsEncoding.encode key.order ++ [])) ++ [])).length
    simp only [natListLength_eq, constructor, encodeNat_zero, encodeNat_one,
      List.length_append, List.length_cons, List.length_nil]
    omega

def Instance.measure (x : Instance) : Nat := 1 + x.axes.length + natLength x.side

theorem Instance.measure_le_encoding (x : Instance) : x.measure ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨axes, side, circuit⟩
  change 1 + axes.length + natLength side ≤
    (constructor 0 (unitPortsEncoding.encode axes ++
      (encodeNat side ++ (BooleanCircuit.binaryEncoding.encode circuit ++ [])))).length
  simp only [natLength_eq, constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil,
    BooleanCircuit.unitList_encode, BooleanCircuit.encodeUnitList_length]
  omega

def Instance.cutoff (x : Instance) : Nat := 32 * x.measure * x.measure

private theorem magnitudeWidth_length (n : Nat) : (magnitudeWidth n).length = Rational.bitCount n := by
  rw [magnitudeWidth, Rational.bitCount]
  split
  · rfl
  · rw [List.length_cons, magnitudeWidth_length (n/2)]
termination_by n

theorem Instance.slots_le_measure (x : Instance) : x.slots.length ≤ x.measure := by
  simp only [Instance.slots, Instance.measure, natLength, List.length_append, List.length_cons, List.length_nil,
    magnitudeWidth_length]
  omega

private theorem natListLength_le (values : List Nat) (cap : Nat) (fits : ∀ n ∈ values, natLength n ≤ cap) :
    natListLength values ≤ 1 + values.length * (3 + cap) := by
  have bound (start : Nat) : values.foldl (fun size n => size + 3 + natLength n) start ≤
      start + values.length * (3 + cap) := by
    induction values generalizing start with
    | nil => simp
    | cons x xs ih =>
      have first := fits x List.mem_cons_self
      have rest := ih (fun n h => fits n (List.mem_cons_of_mem x h)) (start + 3 + natLength x)
      simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  exact bound 1

theorem panchromatic_length_le (x : Instance) (key : GridKey)
    (originWidth : key.origin.length = x.axes.length) (orderWidth : key.order.length = x.axes.length)
    (originFits : ∀ a ∈ key.origin, a ≤ 2^x.slots.length)
    (orderFits : ∀ a ∈ key.order, a ≤ 2^x.slots.length) :
    (Answer.panchromatic key).encodedLength ≤ x.cutoff := by
  let cap := 2*(x.slots.length + 1)+1
  have bounded (v : Nat) (fits : v ≤ 2^x.slots.length) : natLength v ≤ cap := by
    have b := RationalCircuit.bitCount_pow_bound v x.slots.length fits
    dsimp [natLength, cap]
    omega
  have origin := natListLength_le key.origin cap (fun n h => bounded n (originFits n h))
  have order := natListLength_le key.order cap (fun n h => bounded n (orderFits n h))
  rw [originWidth] at origin
  rw [orderWidth] at order
  have axes : x.axes.length ≤ x.measure := by unfold Instance.measure; omega
  have slots : cap ≤ 2*x.measure+3 := by have h := x.slots_le_measure; dsimp [cap]; omega
  have each := Nat.mul_le_mul axes (show 3 + cap ≤ 2*x.measure+6 by omega)
  have positive : 1 ≤ x.measure := by unfold Instance.measure; omega
  have expanded : x.measure * (2*x.measure+6) = 2*(x.measure*x.measure)+6*x.measure := by ring
  have squares : x.measure ≤ x.measure*x.measure := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.measure positive
  rw [expanded] at each
  change 4 + natListLength key.origin + natListLength key.order ≤ 32 * x.measure * x.measure
  rw [Nat.mul_assoc]
  omega

def check (input : Instance × Answer) : Bool :=
  let (x, answer) := input
  match answer with
  | .invalidInstance => !x.valid
  | .panchromatic key => x.valid && answer.encodedLength ≤ x.cutoff && simplexCheck x key

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

private theorem answer_length (x : Instance) (a : Answer) (accepted : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 32 2).eval (Instance.binaryEncoding.encode x).length := by
  have cutoff : x.cutoff = 32 * x.measure^2 := by unfold Instance.cutoff; ring
  have bounded : a.encodedLength ≤ x.cutoff := by
    cases a with
    | invalidInstance =>
      rw [cutoff]
      change 1 ≤ 32 * x.measure^2
      have measurePositive : 1 ≤ x.measure := by unfold Instance.measure; omega
      have positive := Nat.one_le_pow 2 x.measure measurePositive
      omega
    | panchromatic key => exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).2
  rw [← Answer.encodedLength_eq]
  apply bounded.trans
  rw [cutoff]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (x.measure_le_encoding.trans (Nat.le_succ _)) _

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨32, 2⟩
  answer_length_le := answer_length

end TFNP.KuhnSperner
