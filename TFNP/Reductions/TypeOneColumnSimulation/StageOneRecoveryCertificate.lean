import TFNP.Data.Polymatrix.RoundedProfileCertificate
import TFNP.Reductions.TypeOneColumnSimulation.RecoveryCertificate
import TFNP.Reductions.TypeOneColumnSimulation.StageOneArithmetic
import TFNP.Reductions.TypeOneColumnSimulation.StageOneCertificate

/-! # Composing the recovery and rounding certificates -/

namespace TFNP.TypeOneColumnSimulation

open PTime.Encoding PTime.TM Polymatrix
open Polymatrix.GridRounding (roundProfile roundProfile_tm_certificate)

ptime_encoding levelToleranceEncoding : Level × Rational
ptime_encoding recoveryParametersEncoding : (Level × Rational) × Bool
ptime_encoding recoveryGameEncoding : ((Level × Rational) × Bool) × Game
ptime_encoding recoveryArgumentsEncoding : (((Level × Rational) × Bool) × Game) × Profile
ptime_encoding intermediateToleranceEncoding : Rational × Nat
ptime_encoding roundingArgumentsEncoding : Nat × Profile

private def levelToleranceInput : PairInput Level.binaryEncoding Rational.binaryEncoding :=
  PairInput.ofCanonical levelToleranceEncoding (by
    intro l ε
    change constructor 0 (Level.binaryEncoding.encode l ++ (Rational.binaryEncoding.encode ε ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private def recoveryParametersInput : PairInput levelToleranceEncoding boolBinaryEncoding :=
  PairInput.ofCanonical recoveryParametersEncoding (by
    intro values side
    change constructor 0 (levelToleranceEncoding.encode values ++ (boolBinaryEncoding.encode side ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private def recoveryGameInput : PairInput recoveryParametersEncoding Game.binaryEncoding :=
  PairInput.ofCanonical recoveryGameEncoding (by
    intro values g
    change constructor 0 (recoveryParametersEncoding.encode values ++ (Game.binaryEncoding.encode g ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private def recoveryArgumentsInput : PairInput recoveryGameEncoding probabilityProfileEncoding :=
  PairInput.ofCanonical recoveryArgumentsEncoding (by
    intro values p
    change constructor 0 (recoveryGameEncoding.encode values ++ (probabilityProfileEncoding.encode p ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private def intermediateToleranceInput : PairInput Rational.binaryEncoding natBinaryEncoding :=
  PairInput.ofCanonical intermediateToleranceEncoding (by
    intro ε n
    change constructor 0 (Rational.binaryEncoding.encode ε ++ (natBinaryEncoding.encode n ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private def roundingArgumentsInput : PairInput natBinaryEncoding probabilityProfileEncoding :=
  PairInput.ofCanonical roundingArgumentsEncoding (by
    intro n p
    change constructor 0 (natBinaryEncoding.encode n ++ (probabilityProfileEncoding.encode p ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

/-- Collect two certified outputs in the encoding expected by a compiled function. -/
private noncomputable def pack {α β γ : Type}
    {input : BinaryEncoding α} {left : BinaryEncoding β} {right : BinaryEncoding γ}
    {f : α → β} {h : α → γ} (layout : PairInput left right)
    (fst : @Certificate α (fun _ => β) input (fun _ => left) f)
    (snd : @Certificate α (fun _ => γ) input (fun _ => right) h) :
    @Certificate α (fun _ => β × γ) input (fun _ => layout.encoding) (fun x => (f x, h x)) :=
  (layout.adapt (Certificate.identity layout.encoding)).comp (PairCertificate.pair fst snd)

set_option maxHeartbeats 2000000 in
private noncomputable def recoverPlayerCertificate {α : Type} {input : BinaryEncoding α}
    {tol : α → Rational} {game : α → Game} {profile : α → Profile} (level : Level) (side : Bool)
    (ε : @Certificate α (fun _ => Rational) input (fun _ => Rational.binaryEncoding) tol)
    (g : @Certificate α (fun _ => Game) input (fun _ => Game.binaryEncoding) game)
    (p : @Certificate α (fun _ => Profile) input (fun _ => probabilityProfileEncoding) profile) :
    @Certificate α (fun _ => Profile) input (fun _ => probabilityProfileEncoding)
      (fun x => recoverPlayer level (tol x) side (game x) (profile x)) := by
  let l := LinearFixpoint.constantCertificate input Level.binaryEncoding level
  let s := LinearFixpoint.constantCertificate input boolBinaryEncoding side
  let params := pack recoveryParametersInput (pack levelToleranceInput l ε) s
  let args := pack recoveryArgumentsInput (pack recoveryGameInput params g) p
  have raw : @Certificate ((((Level × Rational) × Bool) × Game) × Profile) (fun _ => Profile)
      recoveryArgumentsEncoding (fun _ => probabilityProfileEncoding)
      (fun x => recoverPlayer x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2) :=
    recoverPlayer_tm_certificate
  exact raw.comp args

set_option maxHeartbeats 2000000 in
theorem stageOneRecovery_certified :
    Certified (pairEncoding Game.binaryEncoding probabilityProfileEncoding) probabilityProfileEncoding
      (fun x => recoverStageOneBounded (stageOneTolerance ((stageOneGame x.1).actionCount 0)) x.1 x.2) := by
  obtain ⟨first⟩ := simulatePlayer_certified .eight false
  obtain ⟨twoPasses⟩ := stageOneGame_certified
  let source := PairCertificate.first Game.binaryEncoding probabilityProfileEncoding
  let profile := PairCertificate.second Game.binaryEncoding probabilityProfileEncoding
  let middle := first.comp source
  let target := twoPasses.comp source
  let count := gameActionCount_tm_certificate.comp middle
  let ε := stageOneTolerance_tm_certificate.comp (gameActionCount_tm_certificate.comp target)
  have intermediate : @Certificate (Rational × Nat) (fun _ => Rational)
      intermediateToleranceEncoding (fun _ => Rational.binaryEncoding)
      (fun pair => intermediateTolerance pair.1 pair.2) :=
    intermediateTolerance_tm_certificate
  let η := intermediate.comp (pack intermediateToleranceInput ε count)
  let secondRecovery := recoverPlayerCertificate .eight true ε middle profile
  let firstRecovery := recoverPlayerCertificate .eight false η source secondRecovery
  have rounding : @Certificate (Nat × Profile) (fun _ => Profile)
      roundingArgumentsEncoding (fun _ => probabilityProfileEncoding)
      (fun pair => roundProfile pair.1 pair.2) :=
    roundProfile_tm_certificate
  exact ⟨rounding.comp (pack roundingArgumentsInput (stageOneGrid_tm_certificate.comp source) firstRecovery)⟩

end TFNP.TypeOneColumnSimulation
