import TFNP.Data.Finite
import TFNP.Data.Circuit.Boolean

/-!
# EndOfLine

Two Boolean circuits compute successor and predecessor on fixed-width
vertices. Zero has predecessor zero and a distinct successor. An answer
witnesses a failure of the inverse equations, with the distinguished zero
excluded from the predecessor-then-successor case.

## References

Papadimitriou, [On the complexity of the parity argument](https://doi.org/10.1006/jcss.1994.1004).
-/

namespace TFNP.EndOfLine

open PTime PTime.Encoding

structure Instance where
  successor : BooleanCircuit
  predecessor : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | vertex (v : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding checkInputEncoding : Instance × Answer

def Instance.zero (x : Instance) : Bits := x.successor.zero

def Instance.valid (x : Instance) : Bool :=
  x.successor.validSelfMap && x.predecessor.validSelfMap &&
  x.successor.inputWidth == x.predecessor.inputWidth &&
  x.predecessor.eval x.zero == x.zero && !(x.successor.eval x.zero == x.zero)

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .vertex v) =>
      x.valid && v.length == x.successor.inputWidth &&
        (!(x.predecessor.eval (x.successor.eval v) == v) ||
          (!(v == x.zero) && !(x.successor.eval (x.predecessor.eval v) == v)))

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

theorem Instance.width_le_size (x : Instance) :
    x.successor.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨succ, pred⟩
  have h := succ.inputWidth_le_size
  change succ.inputWidth ≤ (constructor 0
    (BooleanCircuit.binaryEncoding.encode succ ++ (BooleanCircuit.binaryEncoding.encode pred ++ []))).length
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
    have hv : v.length = x.successor.inputWidth := by
      unfold IsSolution at h
      simp only [check, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2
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

/-- The successor-then-predecessor equation fails at some vertex of every valid instance. -/
theorem Instance.exists_successor_mismatch (x : Instance) (valid : x.valid = true) :
    ∃ v : Bits, v.length = x.successor.inputWidth ∧ x.predecessor.eval (x.successor.eval v) ≠ v := by
  have conditions := valid
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at conditions
  have succWidth : x.successor.inputWidth = x.successor.outputWidth := by
    have h := conditions.1.1.1.1
    simp only [BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  have predZero : x.predecessor.eval x.zero = x.zero := conditions.1.2
  have succZero : x.successor.eval x.zero ≠ x.zero := by simpa using conditions.2
  let next : List.Vector Bool x.successor.inputWidth → List.Vector Bool x.successor.inputWidth :=
    fun v => ⟨x.successor.eval v.val, (x.successor.eval_length v.val).trans succWidth.symm⟩
  by_contra missing
  have inv (v : List.Vector Bool x.successor.inputWidth) :
      x.predecessor.eval (next v).val = v.val := by
    by_contra bad
    exact missing ⟨v.val, v.property, bad⟩
  have inj : Function.Injective next := by
    intro u v eq
    exact Subtype.ext ((inv u).symm.trans (eq ▸ inv v))
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective inj ⟨x.zero, x.successor.zero_length⟩
  have zeroHit : (next v).val = x.zero := congrArg Subtype.val hv
  have vZero : v.val = x.zero := by rw [← inv v, zeroHit, predZero]
  apply succZero
  change x.successor.eval v.val = x.zero at zeroHit
  simpa only [vZero] using zeroHit

theorem total : Total problem := by
  intro x
  by_cases valid : x.valid = true
  · obtain ⟨v, width, mismatch⟩ := x.exists_successor_mismatch valid
    refine ⟨.vertex v, ?_⟩
    change check (x, .vertex v) = true
    simp [check, valid, width, mismatch]
  · refine ⟨.invalidInstance, ?_⟩
    change check (x, .invalidInstance) = true
    simp [check, valid]

end TFNP.EndOfLine

namespace TFNP

def endOfLine : TFNPProblem := ⟨⟨EndOfLine.problem, ⟨EndOfLine.verifier⟩⟩, EndOfLine.total⟩

end TFNP
