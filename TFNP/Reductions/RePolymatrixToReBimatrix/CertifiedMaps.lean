import TFNP.Core.ConstantCertificate
import TFNP.Reductions.RePolymatrixToReBimatrix.Maps
import TFNP.Reductions.RePolymatrixToReBimatrix.RecoveryCertificate
import TFNP.Reductions.RePolymatrixToReBimatrix.Shape

/-! # Certified maps at the typed search-problem encodings -/

namespace TFNP.RePolymatrixToReBimatrix

open PTime.Encoding PTime.TM Polymatrix
open RestrictedPolymatrixWSNE (GameData matrixProfileEncoding)

def targetInstance (δ : Rational) (x : RePolymatrix.Instance) :
    ReBimatrix.Instance (bimatrixAccuracy δ.toRat) :=
  ⟨buildData δ x.val, buildData_wellFormed δ x⟩

def recoveredAnswer (x : RePolymatrix.Instance × ReBimatrix.Answer) : RePolymatrix.Answer :=
  recoverProfile (x.1.val, x.2)

private abbrev mapInputEncoding := buildData_graph.inputBoundary.field0.encoding
private abbrev rawRecoveryEncoding := recoverProfile_graph.inputBoundary.field0.encoding

private def mapInput : PairInput Rational.binaryEncoding GameData.binaryEncoding :=
  PairInput.ofCanonical mapInputEncoding (by
    intro δ x
    change constructor 0 (Rational.binaryEncoding.encode δ ++
      (GameData.binaryEncoding.encode x ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

theorem targetInstance_certified (δ : Rational) :
    Certified RePolymatrix.instanceEncoding
      (ReBimatrix.problem (bimatrixAccuracy δ.toRat)).encoding (targetInstance δ) := by
  have raw : @Certificate (Rational × GameData) (fun _ => BimatrixNash.Data)
      mapInputEncoding (fun _ => BimatrixNash.Data.binaryEncoding) (fun x => buildData x.1 x.2) :=
    buildData_tm_certificate
  have projection : @Certificate RePolymatrix.Instance (fun _ => GameData)
      RePolymatrix.instanceEncoding (fun _ => GameData.binaryEncoding) Subtype.val :=
    retypeCertificate (Certificate.identity GameData.binaryEncoding) Subtype.val Subtype.val
      (fun _ => rfl) (fun _ => rfl)
  have fixed := LinearFixpoint.constantCertificate RePolymatrix.instanceEncoding Rational.binaryEncoding δ
  have pair := PairCertificate.pair fixed projection
  exact ⟨retypeCertificate
    (c := RePolymatrix.instanceEncoding) (d := (ReBimatrix.problem (bimatrixAccuracy δ.toRat)).encoding)
    ((mapInput.adapt raw).comp pair) id (targetInstance δ) (fun _ => rfl) (fun _ => rfl)⟩

@[instance_reducible] private def recoveryEncoding :
    BinaryEncoding (RePolymatrix.Instance × ReBimatrix.Answer) where
  encode p := rawRecoveryEncoding.encode (p.1.val, p.2)
  encode_injective x y same := by
    have eq := rawRecoveryEncoding.encode_injective same
    exact Prod.ext (Subtype.ext (congrArg (fun p : GameData × ReBimatrix.Answer => p.1) eq))
      (congrArg (fun p : GameData × ReBimatrix.Answer => p.2) eq)

private def recoveryInput : PairInput RePolymatrix.instanceEncoding probabilityProfileEncoding :=
  PairInput.ofCanonical recoveryEncoding (by
    intro x p
    change constructor 0 (GameData.binaryEncoding.encode x.val ++
      (probabilityProfileEncoding.encode p ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)

theorem recoveredAnswer_certified :
    Certified (pairEncoding RePolymatrix.instanceEncoding probabilityProfileEncoding)
      matrixProfileEncoding recoveredAnswer := by
  have raw : @Certificate (GameData × ReBimatrix.Answer) (fun _ => RePolymatrix.Answer)
      rawRecoveryEncoding (fun _ => matrixProfileEncoding) recoverProfile :=
    recoverProfile_tm_certificate
  have typed := retypeCertificate (c := recoveryEncoding) (d := matrixProfileEncoding)
    raw (fun x => (x.1.val, x.2)) recoveredAnswer (fun _ => rfl) (fun _ => rfl)
  exact ⟨recoveryInput.adapt typed⟩

end TFNP.RePolymatrixToReBimatrix
