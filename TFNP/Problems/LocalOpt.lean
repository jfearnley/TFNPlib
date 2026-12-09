import TFNP.Data.Finite
import TFNP.Data.Circuit.Unsigned

/-!
# LocalOpt

The next-state circuit maps a finite set of fixed-width vertices to itself.
Find a vertex whose next state does not lower the unsigned cost. A syntactically
invalid instance admits an explicit invalid-instance answer.

## References

Fearnley, Goldberg, Hollender and Savani give the circuit formulation in
§3.1 of [The Complexity of Gradient Descent](https://arxiv.org/pdf/2011.01929).
-/

namespace TFNP.LocalOpt

open PTime PTime.Encoding

structure Instance where
  next : BooleanCircuit
  cost : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | vertex (v : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding checkInputEncoding : Instance × Answer

def Instance.valid (x : Instance) : Bool :=
  x.next.validSelfMap && x.cost.valid && x.cost.inputWidth == x.next.inputWidth

def costAt (x : Instance) (v : Bits) : Nat :=
  (x.cost.eval v).foldl unsignedStep 0

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .vertex v) =>
      x.valid && v.length == x.next.inputWidth && costAt x v ≤ costAt x (x.next.eval v)

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

theorem Instance.width_le_size (x : Instance) :
    x.next.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨next, cost⟩
  have h := next.inputWidth_le_size
  change next.inputWidth ≤ (constructor 0
    (BooleanCircuit.binaryEncoding.encode next ++ (BooleanCircuit.binaryEncoding.encode cost ++ []))).length
  simp only [constructor, List.length_append]
  omega

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 4 1).eval (Instance.binaryEncoding.encode x).length := by
  have size := x.width_le_size
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega
  | vertex v =>
    change (x.valid && v.length == x.next.inputWidth && costAt x v ≤ costAt x (x.next.eval v)) =
      true at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have hv := h.1.2
    change (constructor 1 (vertexEncoding.encode v ++ [])).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_one, List.length_cons,
      List.length_nil, BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨4, 1⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

/-! ## Totality -/

theorem total : Total problem := by
  intro x
  by_cases valid : x.valid = true
  · have nextValid : x.next.validSelfMap = true := by
      simp only [Instance.valid, Bool.and_eq_true] at valid
      exact valid.1.1
    have sameWidth : x.next.inputWidth = x.next.outputWidth := by
      simp only [BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at nextValid
      exact nextValid.2
    let : Nonempty (List.Vector Bool x.next.inputWidth) := ⟨⟨x.next.zero, x.next.zero_length⟩⟩
    obtain ⟨v, least⟩ := Finite.exists_min (fun v : List.Vector Bool x.next.inputWidth => costAt x v.val)
    let successor : List.Vector Bool x.next.inputWidth :=
      ⟨x.next.eval v.val, (x.next.eval_length v.val).trans sameWidth.symm⟩
    have dominates : costAt x v.val ≤ costAt x (x.next.eval v.val) := least successor
    refine ⟨.vertex v.val, ?_⟩
    change check (x, .vertex v.val) = true
    simp [check, valid, v.property, dominates]
  · exact ⟨.invalidInstance, by change !x.valid = true; simp [valid]⟩

end TFNP.LocalOpt

namespace TFNP

def localOpt : TFNPProblem := ⟨⟨LocalOpt.problem, ⟨LocalOpt.verifier⟩⟩, LocalOpt.total⟩

end TFNP
