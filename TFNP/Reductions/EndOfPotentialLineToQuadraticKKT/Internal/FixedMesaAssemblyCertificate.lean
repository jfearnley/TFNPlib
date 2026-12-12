import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaAssemblyStageCertificates
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleSectors

/-! # Build the four canonical mesa sectors in sequence -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open PTime.Encoding PTime.TM Backpropagation

private abbrev ParityConstruction :=
  @Certificate ((MesaOracle × BooleanCircuit) × Nat) (fun _ => ClippedBlock)
    parityArgumentsEncoding (fun _ => clippedBlockEncoding)
    (fun input => parityBlock input.1.1 input.1.2 input.2)

private abbrev Assembler (f : EndOfPotentialLine.Instance → AssemblyState) :=
  @Certificate EndOfPotentialLine.Instance (fun _ => AssemblyState)
    EndOfPotentialLine.Instance.binaryEncoding (fun _ => assemblyStateEncoding) f

attribute [local irreducible] realizeSector parityBlock realizeSectorCertificate

set_option maxHeartbeats 2000000 in
private noncomputable def placeSectorCertificate {state : EndOfPotentialLine.Instance → AssemblyState}
    (parity : ParityConstruction) (cert : Assembler state) (xOdd yOdd : Bool) :
    Assembler (fun source => placeSector (state source) (realizeSector source xOdd yOdd)) := by
  let sector := realizeSectorCertificate xOdd yOdd
  let inputs : @Certificate EndOfPotentialLine.Instance (fun _ => AssemblyState × MesaSector)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => assemblySectorInputEncoding)
      (fun source => (state source,realizeSector source xOdd yOdd)) :=
    cert.pairConstructor sector (fun _ _ => rfl)
  let arguments : @Certificate EndOfPotentialLine.Instance (fun _ => (MesaSector × Nat))
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => parityArgumentsEncoding)
      (parityArguments ∘ fun source => (state source,realizeSector source xOdd yOdd)) :=
    Certificate.comp parityArguments_tm_certificate inputs
  let build := fun (input : MesaSector × Nat) => parityBlock input.1.1 input.1.2 input.2
  let fromSource := fun source => parityArguments (state source,realizeSector source xOdd yOdd)
  let block : @Certificate EndOfPotentialLine.Instance (fun _ => ClippedBlock)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => clippedBlockEncoding)
      (build ∘ fromSource) :=
    Certificate.comp (f := fromSource) (g := build) parity arguments
  let frame : @Certificate EndOfPotentialLine.Instance (fun _ => AssemblyState × ClippedBlock)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => appendSectorInputEncoding)
      (fun source => (state source,build (fromSource source))) :=
    cert.pairConstructor block (fun _ _ => rfl)
  exact appendSector_tm_certificate.comp frame

attribute [local irreducible] placeSectorCertificate

set_option maxHeartbeats 2000000 in
noncomputable def canonicalAssemblyCertificate (parity : ParityConstruction) :
    @Certificate EndOfPotentialLine.Instance (fun _ => List AffineGate)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => affineGateListEncoding)
      (fun source => assembleMesaCircuit (realizeSectors source)) := by
  let empty : Assembler (fun _ => initialAssembly) :=
    LinearFixpoint.constantCertificate EndOfPotentialLine.Instance.binaryEncoding
      assemblyStateEncoding initialAssembly
  let first := placeSectorCertificate parity empty false false
  let second := placeSectorCertificate parity first false true
  let third := placeSectorCertificate parity second true false
  let fourth := placeSectorCertificate parity third true true
  simp only [assembleMesaCircuit,realizeSectors,List.foldl_cons,List.foldl_nil]
  exact finishAssembly_tm_certificate.comp fourth

end TFNP.QuadraticKKT.StaircaseSmoothing
