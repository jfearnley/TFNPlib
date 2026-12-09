import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkMapCertificate
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkRecoveryCertificate

/-!
# SinkOfDag-or-EndOfLine reduces to EndOfPotentialLine

Join ranked DAG paths to their mirrors using the partial matching encoded by
the EndOfLine instance. An endpoint yields either a DAG sink or an unmatched
port. The Boolean circuits implement the ranked graph on fixed-width wires.

## References

Göös et al., reduction (2) and Lemma 4 of
[Further Collapses in TFNP](https://arxiv.org/pdf/2202.07761).
-/

namespace TFNP

open PathCompression PTime.Encoding PTime.TM

private theorem networkReduction_correct (x : Source) (z : EndOfPotentialLine.Answer)
    (accepted : EndOfPotentialLine.IsSolution (synthesizedNetwork x) z) :
    PathCompression.IsSolution x (recoverNetworkAnswer (networkData x,z)) := by
  cases early : preliminaryAnswer (networkData x) with
  | some a =>
    have solved := preliminaryAnswer_correct (networkData x) a early
    change PathCompression.IsSolution x a at solved
    simpa only [recoverNetworkAnswer,early] using solved
  | none =>
    obtain ⟨ready⟩ := preliminaryAnswer_ready (networkData x) early
    obtain ⟨valid,width,origin⟩ := synthesizedNetwork_start x ready
    exact recoverNetworkAnswer_correct x ready (synthesizedNetwork x) valid width origin
      (fun w h => (synthesizedNetwork_transition x ready true w h).2.2.2)
      (fun w h => (synthesizedNetwork_transition x ready false w h).2.2.2)
      (fun w h => (synthesizedNetwork_potential x ready w h).2.2) z accepted

private noncomputable def networkSourceFrame : PairInput SinkOfDag.Instance.binaryEncoding EndOfLine.Instance.binaryEncoding :=
  PairInput.ofCanonical networkSourceEncoding (by
    intro dag line
    change constructor 0 (SinkOfDag.Instance.binaryEncoding.encode dag ++
      (EndOfLine.Instance.binaryEncoding.encode line ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])

private noncomputable def networkAnswerFrame : PairInput NetworkData.binaryEncoding EndOfPotentialLine.Answer.binaryEncoding :=
  PairInput.ofCanonical networkRecoveryInputEncoding (by
    intro data a
    change constructor 0 (NetworkData.binaryEncoding.encode data ++
      (EndOfPotentialLine.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])

@[instance_reducible] private def reductionInputEncoding : BinaryEncoding Source :=
  pairEncoding SinkOfDag.Instance.binaryEncoding EndOfLine.Instance.binaryEncoding

private def networkAnswer (p : Source × EndOfPotentialLine.Answer) : Answer :=
  recoverNetworkAnswer (networkData p.1,p.2)

private theorem sourceSolution (x : Source) (a : Answer) (accepted : PathCompression.IsSolution x a) :
    (sinkOfDagOrEndOfLine : Problem).IsSolution x a := by
  cases a with
  | inl dag =>
    change SinkOfDag.IsSolution x.1 dag
    exact accepted
  | inr line =>
    change EndOfLine.IsSolution x.2 line
    exact accepted

set_option maxHeartbeats 1400000 in
private noncomputable def sourceRecoveryCertificate :
    @Certificate (Source × EndOfPotentialLine.Answer) (fun _ => Answer)
      (pairEncoding reductionInputEncoding EndOfPotentialLine.Answer.binaryEncoding)
      (fun _ => taggedEncoding SinkOfDag.Answer.binaryEncoding EndOfLine.Answer.binaryEncoding) networkAnswer := by
  let out := EndOfPotentialLine.Answer.binaryEncoding
  let saved : @Certificate Source (fun _ => NetworkData) reductionInputEncoding
      (fun _ => NetworkData.binaryEncoding) networkData := networkSourceFrame.adapt networkData_tm_certificate
  let data := saved.comp (PairCertificate.first reductionInputEncoding out)
  let answer := PairCertificate.second reductionInputEncoding out
  let repair : @Certificate (NetworkData × EndOfPotentialLine.Answer) (fun _ => Answer)
      (pairEncoding NetworkData.binaryEncoding out)
      (fun _ => taggedEncoding SinkOfDag.Answer.binaryEncoding EndOfLine.Answer.binaryEncoding) recoverNetworkAnswer :=
    networkAnswerFrame.adapt networkRecoveryCertificate
  exact repair.comp (PairCertificate.pair data answer)

set_option maxHeartbeats 1400000 in
noncomputable def sinkOfDagOrEndOfLineToEndOfPotentialLineReduction :
    Reduction (sinkOfDagOrEndOfLine : Problem) (endOfPotentialLine : Problem) where
  map := synthesizedNetwork
  recover := networkAnswer
  map_certified := ⟨networkSourceFrame.adapt synthesizedNetworkCertificate⟩
  recover_certified := ⟨sourceRecoveryCertificate⟩
  correct x z accepted := sourceSolution x (networkAnswer (x,z)) (networkReduction_correct x z accepted)

end TFNP
