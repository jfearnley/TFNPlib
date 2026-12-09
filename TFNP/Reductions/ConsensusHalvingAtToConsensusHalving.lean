import TFNP.Problems.ConsensusHalving.FixedTolerance

/-! # A fixed-tolerance instance reduces to Consensus Halving -/

namespace TFNP.ConsensusHalving

open PTime PTime.Encoding PTime.TM

private def attachTolerance (input : Rational × List Agent) : Instance := atTolerance input.1 input.2

ptime_encoding toleranceInputEncoding : Rational × List Agent
ptime_compile_compact attachTolerance

private noncomputable def toleranceCertificate (epsilon : Rational) :
    @Certificate (List Agent) (fun _ => Instance) agentsEncoding
      (fun _ => Instance.binaryEncoding) (atTolerance epsilon) := by
  let frame : PairInput Rational.binaryEncoding agentsEncoding :=
    PairInput.ofCanonical toleranceInputEncoding (by
      intro epsilon agents
      change constructor 0 (Rational.binaryEncoding.encode epsilon ++ (agentsEncoding.encode agents ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let constant := LinearFixpoint.constantCertificate agentsEncoding Rational.binaryEncoding epsilon
  exact (frame.adapt attachTolerance_tm_certificate).comp
    (PairCertificate.pair constant (Certificate.identity agentsEncoding))

noncomputable def fixedToGeneral (epsilon : Rational) : Reduction (fixedProblem epsilon) problem where
  map := atTolerance epsilon
  recover := Prod.snd
  map_certified := ⟨toleranceCertificate epsilon⟩
  recover_certified := ⟨PairCertificate.second agentsEncoding Answer.binaryEncoding⟩
  correct _ _ h := h

end TFNP.ConsensusHalving
