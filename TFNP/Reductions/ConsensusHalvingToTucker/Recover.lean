import TFNP.Reductions.ConsensusHalvingToTucker.Color

/-! # Recover cuts from a Tucker answer -/

namespace TFNP.ConsensusHalving

open PTime PTime.Encoding PTime.TM

def recoverMeshAnswer (input : Instance × Tucker.Answer) : Answer :=
  let (x, answer) := input
  if x.valid then
    match answer with
    | .complementary p _ => .cuts (recoverCuts (x, p))
    | _ => .cuts []
  else .invalidInstance

ptime_encoding meshRecoveryEncoding : Instance × Tucker.Answer
ptime_compile_compact recoverMeshAnswer

noncomputable def recoverMeshAnswerCertificate :
    @Certificate (Instance × Tucker.Answer) (fun _ => Answer)
      (pairEncoding Instance.binaryEncoding Tucker.Answer.binaryEncoding)
      (fun _ => Answer.binaryEncoding) recoverMeshAnswer := by
  let pair : PairInput Instance.binaryEncoding Tucker.Answer.binaryEncoding :=
    PairInput.ofCanonical meshRecoveryEncoding (by
      intro x a
      change constructor 0 (Instance.binaryEncoding.encode x ++ (Tucker.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact pair.adapt recoverMeshAnswer_tm_certificate

end TFNP.ConsensusHalving
