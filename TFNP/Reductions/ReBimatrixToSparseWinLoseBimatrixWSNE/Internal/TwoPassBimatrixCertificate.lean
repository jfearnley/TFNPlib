import TFNP.Core.ConstantCertificate
import TFNP.Data.Polymatrix.RoundedProfileCertificate
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneArithmetic

/-! # Composing rectangular bimatrix simulations and rounded recovery -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TwoPassBimatrixCertificate

open PTime.Encoding PTime.TM Polymatrix
open Polymatrix.GridRounding (roundProfile roundProfile_tm_certificate)
open TypeOneColumnSimulation (intermediateTolerance intermediateTolerance_tm_certificate)

ptime_encoding simulationEncoding : Bool × Game
ptime_encoding recoveryParametersEncoding : Rational × Bool
ptime_encoding recoveryGameEncoding : (Rational × Bool) × Game
ptime_encoding recoveryArgumentsEncoding : ((Rational × Bool) × Game) × Profile
ptime_encoding intermediateToleranceEncoding : Rational × Nat
ptime_encoding roundingArgumentsEncoding : Nat × Profile

private def simulationInput : PairInput boolBinaryEncoding Game.binaryEncoding :=
  PairInput.ofCanonical simulationEncoding (by
    intro side g
    change constructor 0 (boolBinaryEncoding.encode side ++ (Game.binaryEncoding.encode g ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private def recoveryParametersInput : PairInput Rational.binaryEncoding boolBinaryEncoding :=
  PairInput.ofCanonical recoveryParametersEncoding (by
    intro ε side
    change constructor 0 (Rational.binaryEncoding.encode ε ++ (boolBinaryEncoding.encode side ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private def recoveryGameInput : PairInput recoveryParametersEncoding Game.binaryEncoding :=
  PairInput.ofCanonical recoveryGameEncoding (by
    intro args g
    change constructor 0 (recoveryParametersEncoding.encode args ++ (Game.binaryEncoding.encode g ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private def recoveryArgumentsInput : PairInput recoveryGameEncoding probabilityProfileEncoding :=
  PairInput.ofCanonical recoveryArgumentsEncoding (by
    intro args p
    change constructor 0 (recoveryGameEncoding.encode args ++ (probabilityProfileEncoding.encode p ++ [])) = _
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

private noncomputable def pack {α β γ : Type}
    {input : BinaryEncoding α} {left : BinaryEncoding β} {right : BinaryEncoding γ}
    {f : α → β} {h : α → γ} (layout : PairInput left right)
    (fst : @Certificate α (fun _ => β) input (fun _ => left) f)
    (snd : @Certificate α (fun _ => γ) input (fun _ => right) h) :
    @Certificate α (fun _ => β × γ) input (fun _ => layout.encoding) (fun x => (f x, h x)) :=
  (layout.adapt (Certificate.identity layout.encoding)).comp (PairCertificate.pair fst snd)

theorem orientationCertified {simulate : Bool → Game → Game}
    (raw : @Certificate (Bool × Game) (fun _ => Game) simulationEncoding (fun _ => Game.binaryEncoding)
      (fun pair => simulate pair.1 pair.2)) (side : Bool) :
    Certified Game.binaryEncoding Game.binaryEncoding (simulate side) := by
  let tag := LinearFixpoint.constantCertificate Game.binaryEncoding boolBinaryEncoding side
  exact ⟨raw.comp (pack simulationInput tag (Certificate.identity Game.binaryEncoding))⟩

set_option maxHeartbeats 2000000 in
private noncomputable def recoveryCall {α : Type} {input : BinaryEncoding α}
    {recover : Rational → Bool → Game → Profile → Profile}
    (raw : @Certificate (((Rational × Bool) × Game) × Profile) (fun _ => Profile)
      recoveryArgumentsEncoding (fun _ => probabilityProfileEncoding)
      (fun x => recover x.1.1.1 x.1.1.2 x.1.2 x.2))
    {tol : α → Rational} {game : α → Game} {profile : α → Profile} (side : Bool)
    (ε : @Certificate α (fun _ => Rational) input (fun _ => Rational.binaryEncoding) tol)
    (g : @Certificate α (fun _ => Game) input (fun _ => Game.binaryEncoding) game)
    (p : @Certificate α (fun _ => Profile) input (fun _ => probabilityProfileEncoding) profile) :
    @Certificate α (fun _ => Profile) input (fun _ => probabilityProfileEncoding)
      (fun x => recover (tol x) side (game x) (profile x)) := by
  let tag := LinearFixpoint.constantCertificate input boolBinaryEncoding side
  let args := pack recoveryArgumentsInput (pack recoveryGameInput (pack recoveryParametersInput ε tag) g) p
  exact raw.comp args

set_option maxHeartbeats 3000000 in
/-- Run the two certified recoveries in reverse order and round to the
source grid, with the intermediate tolerance calculated from the size
of the middle game. -/
theorem twoPassRoundedCertified {simulate : Bool → Game → Game}
    {recover : Rational → Bool → Game → Profile → Profile} {size : Game → Nat}
    {tolerance : Nat → Rational} {grid : Game → Nat}
    (forward : ∀ side, Certified Game.binaryEncoding Game.binaryEncoding (simulate side))
    (backward : @Certificate (((Rational × Bool) × Game) × Profile) (fun _ => Profile)
      recoveryArgumentsEncoding (fun _ => probabilityProfileEncoding)
      (fun x => recover x.1.1.1 x.1.1.2 x.1.2 x.2))
    (actionCount : @Certificate Game (fun _ => Nat) Game.binaryEncoding (fun _ => natBinaryEncoding) size)
    (tol : @Certificate Nat (fun _ => Rational) natBinaryEncoding (fun _ => Rational.binaryEncoding) tolerance)
    (gridCertificate : @Certificate Game (fun _ => Nat) Game.binaryEncoding (fun _ => natBinaryEncoding) grid) :
    Certified (pairEncoding Game.binaryEncoding probabilityProfileEncoding) probabilityProfileEncoding
      (fun x =>
        let middle := simulate false x.1
        let target := simulate true middle
        let ε := tolerance (size target)
        let η := intermediateTolerance ε (size middle)
        roundProfile (grid x.1) (recover η false x.1 (recover ε true middle x.2))) := by
  obtain ⟨first⟩ := forward false
  obtain ⟨second⟩ := forward true
  let source := PairCertificate.first Game.binaryEncoding probabilityProfileEncoding
  let profile := PairCertificate.second Game.binaryEncoding probabilityProfileEncoding
  let middle := first.comp source
  let target := second.comp middle
  let ε := tol.comp (actionCount.comp target)
  have intermediate : @Certificate (Rational × Nat) (fun _ => Rational) intermediateToleranceEncoding
      (fun _ => Rational.binaryEncoding) (fun x => intermediateTolerance x.1 x.2) :=
    intermediateTolerance_tm_certificate
  let η := intermediate.comp (pack intermediateToleranceInput ε (actionCount.comp middle))
  let secondRecovery := recoveryCall backward true ε middle profile
  let firstRecovery := recoveryCall backward false η source secondRecovery
  have rounding : @Certificate (Nat × Profile) (fun _ => Profile) roundingArgumentsEncoding
      (fun _ => probabilityProfileEncoding) (fun x => roundProfile x.1 x.2) := roundProfile_tm_certificate
  exact ⟨rounding.comp (pack roundingArgumentsInput (gridCertificate.comp source) firstRecovery)⟩

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TwoPassBimatrixCertificate
