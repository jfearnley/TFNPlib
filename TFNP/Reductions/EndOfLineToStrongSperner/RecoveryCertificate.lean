import TFNP.Reductions.EndOfLineToStrongSperner.RecoveryProgram

/-! # Recover a line endpoint with three calls to the certified verifier -/

namespace TFNP.PlanarPath

open EndOfLineToLeaf (inverseAt)
open PTime PTime.Encoding PTime.TM

private def selectNearbyIndex (i : Nat) (a b c : Bool) : Option Nat :=
  match a with
  | true => some (i-1)
  | false =>
    match b with
    | true => some i
    | false =>
      match c with
      | true => some (i+1)
      | false => none

private theorem selectNearby_eq (x : EndOfLine.Instance) (i : Nat) (a b c : Bool) :
    (if a then EndOfLine.Answer.vertex (bitsAt x (i-1)) else if b then .vertex (bitsAt x i)
      else if c then .vertex (bitsAt x (i+1)) else .vertex x.zero) =
    (match selectNearbyIndex i a b c with
      | some j => .vertex (bitsAt x j)
      | none => .vertex x.zero) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem stagedNearby_eq (input : NearbyInput) : stagedNearby input = recoverNearbyLine input := by
  rcases input with ⟨x,p⟩
  let i := colorAddress (p.y/16)/6
  let a := nearbyIndexCheck (x,i-1)
  let b := nearbyIndexCheck (x,i)
  let c := nearbyIndexCheck (x,i+1)
  have first : tickNearby (beginNearby (x,p)) = ⟨x,i,[a]⟩ := rfl
  have second : tickNearby ⟨x,i,[a]⟩ = ⟨x,i,[b,a]⟩ := rfl
  have third : tickNearby ⟨x,i,[b,a]⟩ = ⟨x,i,[c,b,a]⟩ := rfl
  rw [stagedNearby,first,second,third]
  change (if !x.valid then EndOfLine.Answer.invalidInstance else if !inverseAt x x.zero then .vertex x.zero
    else if a then .vertex (bitsAt x (i-1)) else if b then .vertex (bitsAt x i)
    else if c then .vertex (bitsAt x (i+1)) else .vertex x.zero) = _
  simp only [recoverNearbyLine,nearbyLineIndices,List.find?_cons,List.find?_nil]
  change _ = (if !x.valid then EndOfLine.Answer.invalidInstance else if !inverseAt x x.zero then .vertex x.zero
    else match selectNearbyIndex i a b c with
      | some j => .vertex (bitsAt x j)
      | none => .vertex x.zero)
  rw [selectNearby_eq x i a b c]

private noncomputable def tickNearbyCertificate :
    @Certificate NearbyChecks (fun _ => NearbyChecks) NearbyChecks.binaryEncoding
      (fun _ => NearbyChecks.binaryEncoding) tickNearby := by
  let frame : PairInput NearbyChecks.binaryEncoding nearbyBoolEncoding :=
    PairInput.ofCanonical nearbyCheckFrameEncoding (by
      intro state checked
      change constructor 0 (NearbyChecks.binaryEncoding.encode state ++ (nearbyBoolEncoding.encode checked ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let answer := EndOfLine.check_tm_certificate.comp askNearby_tm_certificate
  exact (frame.adapt saveNearby_tm_certificate).comp (PairCertificate.pair
    (Certificate.identity NearbyChecks.binaryEncoding) answer)

noncomputable def recoverNearbyLineCertificate :
    @Certificate NearbyInput (fun _ => EndOfLine.Answer) nearbyInputEncoding
      (fun _ => EndOfLine.Answer.binaryEncoding) recoverNearbyLine := by
  let staged : @Certificate NearbyInput (fun _ => EndOfLine.Answer) nearbyInputEncoding
      (fun _ => EndOfLine.Answer.binaryEncoding) stagedNearby :=
    finishNearby_tm_certificate.comp (tickNearbyCertificate.comp (tickNearbyCertificate.comp
      (tickNearbyCertificate.comp beginNearby_tm_certificate)))
  exact retypeCertificate staged id recoverNearbyLine (fun _ => rfl)
    fun p => congrArg EndOfLine.Answer.binaryEncoding.encode (stagedNearby_eq p).symm

noncomputable def recoverFoldedLineCertificate :
    @Certificate FoldedRecoveryInput (fun _ => EndOfLine.Answer) foldedRecoveryInputEncoding
      (fun _ => EndOfLine.Answer.binaryEncoding) recoverFoldedLine := by
  let frame : PairInput EndOfLine.Instance.binaryEncoding GridPoint.binaryEncoding :=
    PairInput.ofCanonical nearbyInputEncoding (by
      intro x p
      change constructor 0 (EndOfLine.Instance.binaryEncoding.encode x ++ (GridPoint.binaryEncoding.encode p ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let restore := restorePlanarPointCertificate.comp coordinatesForAnswer_tm_certificate
  exact (frame.adapt recoverNearbyLineCertificate).comp (PairCertificate.pair sourceForAnswer_tm_certificate restore)

end TFNP.PlanarPath
