import TFNP.Data.Finite
import TFNP.Data.Circuit.Boolean

/-!
# Pigeon

Find a preimage of zero or a collision in a Boolean circuit from fixed-width
vertices to vertices of the same width. Invalid circuits admit an explicit
invalid-instance answer.

## References

See Papadimitriou, [On the complexity of the parity argument](https://doi.org/10.1006/jcss.1994.1004),
for the pigeonhole search principle.
-/

namespace TFNP.Pigeon

open PTime PTime.Encoding

abbrev Instance := BooleanCircuit

inductive Answer where
  | invalidInstance
  | preimageZero (x : Bits)
  | collision (x y : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding checkInputEncoding : Instance × Answer

def check : Instance × Answer → Bool
  | (c, .invalidInstance) => !c.validSelfMap
  | (c, .preimageZero x) =>
      c.validSelfMap && x.length == c.inputWidth && c.eval x == c.zero
  | (c, .collision x y) =>
      c.validSelfMap && x.length == c.inputWidth && y.length == c.inputWidth &&
        !(x == y) && c.eval x == c.eval y

def IsSolution (c : Instance) (a : Answer) : Prop := check (c, a) = true

private theorem answer_length (c : Instance) (a : Answer) (h : IsSolution c a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 10 1).eval (BooleanCircuit.binaryEncoding.encode c).length := by
  have bound := c.inputWidth_le_size
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega
  | preimageZero x =>
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at h
    have hx := h.1.2
    change (constructor 1 (vertexEncoding.encode x ++ [])).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_one, List.length_cons,
      List.length_nil, BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega
  | collision x y =>
    have ha := (show (c.validSelfMap && x.length == c.inputWidth &&
      y.length == c.inputWidth && !(x == y) && c.eval x == c.eval y) = true from h)
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    have hx := ha.1.1.1.2
    have hy := ha.1.1.2
    change (constructor 2 (vertexEncoding.encode x ++ (vertexEncoding.encode y ++ []))).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_two, List.length_cons,
      List.length_nil, BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := BooleanCircuit.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨10, 1⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (BooleanCircuit.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

/-! ## Totality -/

theorem total : Total problem := by
  intro c
  by_cases valid : c.validSelfMap = true
  · have sameWidth : c.inputWidth = c.outputWidth := by
      have parts := valid
      simp only [BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at parts
      exact parts.2
    let next : List.Vector Bool c.inputWidth → List.Vector Bool c.inputWidth :=
      fun v => ⟨c.eval v.val, c.eval_length v.val |>.trans sameWidth.symm⟩
    by_cases injective : Function.Injective next
    · obtain ⟨v, hv⟩ := Finite.surjective_of_injective injective ⟨c.zero, c.zero_length⟩
      refine ⟨.preimageZero v.val, ?_⟩
      change check (c, .preimageZero v.val) = true
      have hit : c.eval v.val = c.zero := congrArg Subtype.val hv
      simp [check, valid, v.property, hit]
    · obtain ⟨u, v, same, distinct⟩ := Function.not_injective_iff.mp injective
      refine ⟨.collision u.val v.val, ?_⟩
      change check (c, .collision u.val v.val) = true
      have hit : c.eval u.val = c.eval v.val := congrArg Subtype.val same
      have different : u.val ≠ v.val := fun eq => distinct (Subtype.ext eq)
      simp [check, valid, u.property, v.property, hit, different]
  · exact ⟨.invalidInstance, by change !c.validSelfMap = true; simp [valid]⟩

end TFNP.Pigeon

namespace TFNP

def pigeon : TFNPProblem := ⟨⟨Pigeon.problem, ⟨Pigeon.verifier⟩⟩, Pigeon.total⟩

end TFNP
