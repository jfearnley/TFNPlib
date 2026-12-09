import TFNP.Core.ConstantCertificate
import TFNP.Problems.ConsensusHalving.Verifier

/-! # Consensus Halving at a fixed rational tolerance -/

namespace TFNP.ConsensusHalving

open PTime PTime.Encoding PTime.TM

def atTolerance (epsilon : Rational) (agents : List Agent) : Instance := ⟨agents, epsilon⟩

private theorem fixedAnswerLength (epsilon : Rational) (agents : List Agent) (a : Answer)
    (accepted : IsSolution (atTolerance epsilon agents) a) :
    (Answer.binaryEncoding.encode a).length ≤
      (PolynomialBound.mk (128 * (epsilon.encodedLength + 2)^4) 4).eval (agentsEncoding.encode agents).length := by
  let n := (agentsEncoding.encode agents).length
  let m := epsilon.encodedLength + 2
  have limit : (atTolerance epsilon agents).size + 1 ≤ m * (n + 1) := by
    have count : listEncodingSize agentSize agents = n := by
      have same := (atTolerance epsilon agents).size_eq
      change 1 + listEncodingSize agentSize agents + epsilon.encodedLength =
        (constructor 0 (agentsEncoding.encode agents ++ (Rational.binaryEncoding.encode epsilon ++ []))).length at same
      simp only [constructor, encodeNat_zero, List.length_cons, List.length_append, List.length_nil,
        ← Rational.encodedLength_eq] at same
      change _ = n
      omega
    change 1 + listEncodingSize agentSize agents + epsilon.encodedLength + 1 ≤ m * (n + 1)
    rw [count, Nat.mul_succ]
    have more := Nat.mul_le_mul_right n (show 1 ≤ m by simp [m])
    simp only [Nat.one_mul] at more
    dsimp [m] at more ⊢
    omega
  have original := problem.answer_length_le (atTolerance epsilon agents) a accepted
  change (Answer.binaryEncoding.encode a).length ≤ 128 * ((Instance.binaryEncoding.encode (atTolerance epsilon agents)).length + 1)^4 at original
  rw [← (atTolerance epsilon agents).size_eq] at original
  have scaled := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left limit 4)
  rw [Nat.mul_pow, ← Nat.mul_assoc] at scaled
  exact original.trans scaled

def fixedProblem (epsilon : Rational) : Problem where
  Instance := List Agent
  Answer := Answer
  encoding := agentsEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution agents answer := IsSolution (atTolerance epsilon agents) answer
  answerBound := ⟨128 * (epsilon.encodedLength + 2)^4, 4⟩
  answer_length_le := fixedAnswerLength epsilon

private def prepare (input : Rational × List Agent × Answer) : Instance × Answer :=
  (atTolerance input.1 input.2.1, input.2.2)

ptime_encoding fixedInputEncoding : List Agent × Answer
ptime_encoding prepareEncoding : Rational × List Agent × Answer
ptime_compile prepare

private noncomputable def prepareCertificate (epsilon : Rational) :
    @Certificate (List Agent × Answer) (fun _ => Instance × Answer) fixedInputEncoding
      (fun _ => checkInputEncoding) (fun x => prepare (epsilon, x)) := by
  let frame : PairInput Rational.binaryEncoding fixedInputEncoding :=
    PairInput.ofCanonical prepareEncoding (by
      intro epsilon x
      change constructor 0 (Rational.binaryEncoding.encode epsilon ++ (fixedInputEncoding.encode x ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let constant := LinearFixpoint.constantCertificate fixedInputEncoding Rational.binaryEncoding epsilon
  exact (frame.adapt prepare_tm_certificate).comp
    (PairCertificate.pair constant (Certificate.identity fixedInputEncoding))

noncomputable def fixedVerifier (epsilon : Rational) : Verifier (fixedProblem epsilon) where
  check x := check (atTolerance epsilon x.1, x.2)
  input := PairInput.ofCanonical fixedInputEncoding (by
    intro agents a
    change constructor 0 (agentsEncoding.encode agents ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl)
  certified := ⟨check_tm_certificate.comp (prepareCertificate epsilon)⟩
  correct _ _ := Iff.rfl

end TFNP.ConsensusHalving

namespace TFNP

def consensusHalvingAt (epsilon : Rational) : FNPProblem :=
  ⟨ConsensusHalving.fixedProblem epsilon, ⟨ConsensusHalving.fixedVerifier epsilon⟩⟩

end TFNP
