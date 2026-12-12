import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickSynthesis
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgramCertificate
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGameCertificate
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.JoinCertificate

/-! # Compose certified construction of the arithmetic circuit and the game -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal

open PTime.Encoding PTime.TM BooleanCircuit

noncomputable def program (g : DiscreteBrouwer2D.Instance) : RegisterProgram.Program :=
  BrouwerProgram.compile (ThickGrid.axis g, (ThickGrid.circuit g).assembleNandNetlist)

noncomputable def build (g : DiscreteBrouwer2D.Instance) : PathPolymatrixNash.Instance 400 :=
  Caterpillar.joinInstance (GateGame.links (program g))

ptime_encoding programInputEncoding : List Unit × NandNetlist

noncomputable def buildCertificate :
    @Certificate DiscreteBrouwer2D.Instance (fun _ => PathPolymatrixNash.Instance 400)
      DiscreteBrouwer2D.Instance.binaryEncoding
      (fun _ => PolymatrixWSNE.instanceEncodingFor (PathPolymatrixNash.WellFormed 400)) build := by
  let net := lowerToNand_tm_certificate.comp ThickGrid.circuitCertificate
  let layout : PairInput unitPortsEncoding NandNetlist.binaryEncoding :=
    PairInput.ofCanonical programInputEncoding (by
      intro a c
      change constructor 0 (unitPortsEncoding.encode a ++ (NandNetlist.binaryEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let slp := (layout.adapt BrouwerProgram.compileProgram_tm_certificate).comp
    (PairCertificate.pair ThickGrid.axisCertificate net)
  let makeGame := Caterpillar.joinProgram_tm_certificate.comp (GateGame.linksProgram_tm_certificate.comp slp)
  exact retypeCertificate makeGame id build (fun _ => rfl) (fun _ => rfl)

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal
