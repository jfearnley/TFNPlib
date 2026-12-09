import TFNP.Data.Circuit.Unsigned

/-!
# UniqueForwardEOPL and its unit-increment variant

Find an active vertex that ends an increasing line, a bad potential step,
or two active vertices with overlapping potentials. For the unit-increment
variant, every increment other than one is bad and overlap is equality.

## References

Fearnley, Gordon, Mehta and Savani, Definitions 15 and 17 of
[Unique End of Potential Line](https://arxiv.org/pdf/1811.03841v1#page=21).
-/

namespace TFNP.UniqueForwardEOPL

open PTime PTime.Encoding
open LocalOpt (unsigned)

structure Instance where
  successor : BooleanCircuit
  potential : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | endOrBadStep (v : Bits)
  | overlappingPotentials (v w : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

def Instance.value (x : Instance) (v : Bits) : Nat := unsigned (x.potential.eval v)

def Instance.valid (x : Instance) : Bool :=
  x.successor.validSelfMap && x.potential.valid && x.potential.inputWidth == x.successor.inputWidth &&
    x.successor.eval x.successor.zero != x.successor.zero && x.value x.successor.zero == 0

def checkWith (unitIncrement : Bool) : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .endOrBadStep v) =>
    let next := x.successor.eval v
    x.valid && v.length == x.successor.inputWidth && v != next &&
      (x.successor.eval next == next ||
        if unitIncrement then x.value next != x.value v + 1 else x.value next ≤ x.value v)
  | (x, .overlappingPotentials v w) =>
    let p := x.value v
    let q := x.value w
    let next := x.successor.eval v
    x.valid && v.length == x.successor.inputWidth && w.length == x.successor.inputWidth &&
      v != w && v != next && w != x.successor.eval w &&
      (p == q || (!unitIncrement && p < q && q < x.value next))

def IsSolution (unitIncrement : Bool) (x : Instance) (a : Answer) : Prop := checkWith unitIncrement (x, a) = true

private theorem answer_length (unitIncrement : Bool) (x : Instance) (a : Answer) (h : IsSolution unitIncrement x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 10 1).eval (Instance.binaryEncoding.encode x).length := by
  have size : x.successor.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
    rcases x with ⟨successor, potential⟩
    change successor.inputWidth ≤ (constructor 0 (BooleanCircuit.binaryEncoding.encode successor ++
      (BooleanCircuit.binaryEncoding.encode potential ++ []))).length
    have h := successor.inputWidth_le_size
    simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil]
    omega
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp [constructor, encodeNat_zero, TM.PolynomialBound.eval]
    omega
  | endOrBadStep v =>
    simp only [IsSolution, checkWith, Bool.and_eq_true, beq_iff_eq] at h
    change (constructor 1 (vertexEncoding.encode v ++ [])).length ≤ _
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil,
      BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega
  | overlappingPotentials v w =>
    simp only [IsSolution, checkWith, Bool.and_eq_true, beq_iff_eq] at h
    change (constructor 2 (vertexEncoding.encode v ++ (vertexEncoding.encode w ++ []))).length ≤ _
    simp only [constructor, encodeNat_two, List.length_append, List.length_cons, List.length_nil,
      BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega

def problem (unitIncrement : Bool) : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution unitIncrement
  answerBound := ⟨10, 1⟩
  answer_length_le := answer_length unitIncrement

/-! ## Solution verifiers -/

def check := checkWith false
def checkUnit := checkWith true

ptime_encoding checkInputEncoding : Instance × Answer
ptime_compile check
ptime_compile checkUnit

private def frame : PairInput Instance.binaryEncoding Answer.binaryEncoding :=
  PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++
      (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

def verifier : Verifier (problem false) where
  check := check
  input := frame
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

def unitVerifier : Verifier (problem true) where
  check := checkUnit
  input := frame
  certified := ⟨checkUnit_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.UniqueForwardEOPL

namespace TFNP

def uniqueForwardEOPL : FNPProblem := ⟨UniqueForwardEOPL.problem false, ⟨UniqueForwardEOPL.verifier⟩⟩

def uniqueForwardEOPLPlusOne : FNPProblem := ⟨UniqueForwardEOPL.problem true, ⟨UniqueForwardEOPL.unitVerifier⟩⟩

end TFNP
