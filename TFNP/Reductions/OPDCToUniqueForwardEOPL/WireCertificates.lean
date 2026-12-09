import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.WireFinishCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.WireStages

/-! # Programs for the scheduled OPDC forward line -/

namespace TFNP.OPDC.SliceWalk

open PTime PTime.Encoding PTime.TM ProgramCircuit

set_option maxRecDepth 10000
set_option maxHeartbeats 0
ptime_compile inputAxes as opdcInputAxes
ptime_compile outputAxes as opdcOutputAxes

private noncomputable def prepareOPDCWireProgram_tm_certificate :
    @Certificate (Mode × Bits) (fun _ => WireResult) wireProgramInputEncoding
      (fun _ => wireResultEncoding) prepareWireProgram := by
  let validity : PairInput (inferInstance : BinaryEncoding Bool) frontierResultEncoding :=
    PairInput.ofCanonical wireValidityResultEncoding (by
      intro valid step
      change constructor 0 (encodeBool valid ++ (frontierResultEncoding.encode step ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl)
  let selection : PairInput wireResultEncoding wireValidityResultEncoding :=
    PairInput.ofCanonical wireSelectionEncoding (by
      intro decoded checked
      change constructor 0 (wireResultEncoding.encode decoded ++ (wireValidityResultEncoding.encode checked ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let frontier := evaluateOPDCFrontier_tm_certificate.comp readOPDCWireFrontier_tm_certificate
  let checked := (validity.adapt (Certificate.identity wireValidityResultEncoding)).comp
    (PairCertificate.pair validateOPDCWireFrontier_tm_certificate frontier)
  let select := (selection.adapt chooseOPDCWireVertex_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity wireResultEncoding) checked)
  exact (funext finishWireSelection_eq) ▸ select.comp decodeOPDCWire_tm_certificate

noncomputable def rawCertificate :
    @Certificate (Mode × Bits) (fun _ => Bits) wireProgramInputEncoding (fun _ => Raw.encoding) wireProgram :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp
    (finishOPDCWireProgram_tm_certificate.comp prepareOPDCWireProgram_tm_certificate)

end TFNP.OPDC.SliceWalk
