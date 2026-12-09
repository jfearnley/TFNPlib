import TFNP.Reductions.LinearFixpointToBrouwer.Program

/-!
# LinearFixpoint reduces to Brouwer

Keep the linear circuit and choose the mesh so that a small residual locates
a feasible exact fixed point in the sample's linear region. Recovery uses
the checked trace from the Brouwer answer to construct that region.

## References

Etessami and Yannakakis, §5 and Theorem 26 of
[On the Complexity of Nash Equilibria and Other Fixed Points](https://homepages.inf.ed.ac.uk/kousha/nash_focs07_full_j_spec_issue_sub.pdf).
-/

namespace TFNP.LinearFixpoint

open PTime PTime.Encoding PTime.TM LinearSystem

ptime_encoding brouwerRecoveryInputEncoding : BrouwerRecoveryInput
ptime_encoding brouwerRecoverySampleEncoding : BrouwerRecoverySample
ptime_encoding brouwerRecoveryFinishEncoding : BrouwerRecoverySample × List Rational

ptime_compile_compact [
  linearLipschitzTicks as linearLipschitzTicks,
  brouwerInstance as buildBrouwerInstance,
  prepareBrouwerSample as prepareBrouwerSample,
  brouwerRecoveryRegion as brouwerRecoveryRegion,
  finishBrouwerRecovery as finishBrouwerRecovery
]

private def brouwerRecoveryFrame : PairInput Instance.binaryEncoding Brouwer.Answer.binaryEncoding :=
  PairInput.ofCanonical brouwerRecoveryInputEncoding (by
    intro x answer
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Brouwer.Answer.binaryEncoding.encode answer ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private noncomputable def recoverBrouwerCertificate :
    @Certificate BrouwerRecoveryInput (fun _ => Answer) brouwerRecoveryInputEncoding
      (fun _ => Answer.binaryEncoding) recoverBrouwer := by
  let frame : PairInput brouwerRecoverySampleEncoding integerRecoveryOutputEncoding :=
    PairInput.ofCanonical brouwerRecoveryFinishEncoding (by
      intro sample result
      change constructor 0 (brouwerRecoverySampleEncoding.encode sample ++
        (integerRecoveryOutputEncoding.encode result ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let solve := integerRecoveryProgramCertificate.comp brouwerRecoveryRegion_tm_certificate
  let pack := PairCertificate.pair (Certificate.identity brouwerRecoverySampleEncoding) solve
  exact ((frame.adapt finishBrouwerRecovery_tm_certificate).comp pack).comp prepareBrouwerSample_tm_certificate

noncomputable def toBrouwer : Reduction problem Brouwer.problem :=
  Reduction.ofCompiled brouwerInstance recoverBrouwer ⟨buildBrouwerInstance_tm_certificate⟩
    brouwerRecoveryFrame ⟨recoverBrouwerCertificate⟩ recoverBrouwer_correct

end TFNP.LinearFixpoint

namespace TFNP

noncomputable abbrev linearFixpointToBrouwerReduction := LinearFixpoint.toBrouwer

end TFNP
