import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkRecovery
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkTransitionCertificate
import TFNP.Core.TaggedSum

/-! # Polynomial-time recovery of either source answer -/

namespace TFNP.PathCompression

open PTime PTime.Encoding PTime.TM

ptime_encoding networkRecoveryInputEncoding : NetworkData × EndOfPotentialLine.Answer
ptime_encoding networkOutputEncoding : Answer

ptime_compile preliminaryAnswer as preliminaryAnswer
ptime_compile cursorAnswer as cursorAnswer
ptime_compile recoverNetworkAnswer as recoverNetworkAnswer

private def retagAnswer : Raw.Streaming.Transducer (Fin 4) where
  initial := 0
  next
    | 0, bit => if bit then 1 else 3
    | 1, _ => 2
    | _, _ => 3
  emit
    | 0, bit => [!bit]
    | 3, bit => [bit]
    | _, _ => []
  blockBound := 1
  emit_length := by decide
  finish_length := by decide

private theorem retagAnswer_copy (wire : Bits) : retagAnswer.scan 3 wire = (3,wire) := by
  induction wire with
  | nil => rfl
  | cons b wire ih =>
    change ((retagAnswer.scan 3 wire).1,b::(retagAnswer.scan 3 wire).2) = _
    rw [ih]

private theorem retagAnswer_left (wire : Bits) : retagAnswer.translate (false::wire) = true::wire := by
  change [true] ++ (retagAnswer.scan 3 wire).2 ++ [] = _
  rw [retagAnswer_copy,List.append_nil]
  rfl

private theorem retagAnswer_right (wire : Bits) : retagAnswer.translate (true::true::false::wire) = false::wire := by
  change [false] ++ (retagAnswer.scan 3 wire).2 ++ [] = _
  rw [retagAnswer_copy,List.append_nil]
  rfl

private noncomputable def retagAnswerCertificate :
    @Certificate Answer (fun _ => Answer) networkOutputEncoding
      (fun _ => taggedEncoding SinkOfDag.Answer.binaryEncoding EndOfLine.Answer.binaryEncoding) id := by
  refine retypeCertificate retagAnswer.certificate networkOutputEncoding.encode id (fun _ => rfl) ?_
  intro a
  cases a with
  | inl dag =>
    let payload := SinkOfDag.Answer.binaryEncoding.encode dag
    change true :: payload = retagAnswer.translate (constructor 0 (payload ++ []))
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append,retagAnswer_left]
  | inr line =>
    let payload := EndOfLine.Answer.binaryEncoding.encode line
    change false :: payload = retagAnswer.translate (constructor 1 (payload ++ []))
    simp only [constructor,encodeNat_one,List.append_nil,List.cons_append,List.nil_append,retagAnswer_right]

noncomputable def networkRecoveryCertificate :
    @Certificate (NetworkData × EndOfPotentialLine.Answer) (fun _ => Answer) networkRecoveryInputEncoding
      (fun _ => taggedEncoding SinkOfDag.Answer.binaryEncoding EndOfLine.Answer.binaryEncoding) recoverNetworkAnswer := by
  let stage : @Certificate (NetworkData × EndOfPotentialLine.Answer) (fun _ => Answer) networkRecoveryInputEncoding
      (fun _ => networkOutputEncoding) recoverNetworkAnswer := recoverNetworkAnswer_tm_certificate
  exact retagAnswerCertificate.comp stage

end TFNP.PathCompression
