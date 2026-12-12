import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickLabel
import TFNP.Data.Circuit.ProgramCircuit

/-! # Synthesize the two-bit color circuit used by the arithmetic program -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid

open PTime PTime.Encoding PTime.TM PTime.TM.Runtime Turing BooleanCircuit
open DiscreteBrouwer2D (vertexEncoding_eq)

abbrev LabelInput := DiscreteBrouwer2D.Instance × Bits

ptime_encoding labelInputEncoding : LabelInput

private noncomputable def labelCertificate :
    @Certificate LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) label :=
  (Raw.deserializeBoolList vertexEncoding vertexEncoding_eq).comp
    (retypeCertificate label_tm_certificate id label (fun _ => rfl) (fun _ => rfl))

private noncomputable def tapes :=
  @Certificate.workTapes LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) label labelCertificate
private noncomputable def states :=
  @Certificate.states LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) label labelCertificate
private noncomputable def time :=
  @Certificate.time LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) label labelCertificate
private noncomputable def machine : MultiTapeTM tapes Bool (Fin states) :=
  @Certificate.machine LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) label labelCertificate
private noncomputable def code : Code tapes (Fin states) := machineCode machine

private def makePorts (input : Bits × List Unit) : ProgramCircuit.Ports :=
  let (encoded, axis) := input
  ⟨false :: encoded, axis ++ axis, [(), ()]⟩

private def ports (g : DiscreteBrouwer2D.Instance) : ProgramCircuit.Ports :=
  makePorts (DiscreteBrouwer2D.Instance.binaryEncoding.encode g, axis g)

noncomputable def circuit (g : DiscreteBrouwer2D.Instance) : BooleanCircuit :=
  ProgramCircuit.build (.ofCode code) time (ports g)

private theorem inputEncoding_eq (g : DiscreteBrouwer2D.Instance) (w : Bits) :
    labelInputEncoding.encode (g, w) = (ports g).header ++ encodeList encodeBool w := by
  change constructor 0 (DiscreteBrouwer2D.Instance.binaryEncoding.encode g ++
    (vertexEncoding.encode w ++ [])) = _
  simp only [ports, makePorts, constructor, encodeNat_zero, vertexEncoding_eq,
    List.append_nil, List.cons_append, List.nil_append]

attribute [local irreducible] labelCertificate code

theorem circuit_correct (g : DiscreteBrouwer2D.Instance) (w : Bits) (width : w.length = 2*(axis g).length) :
    (circuit g).valid = true ∧ (circuit g).inputWidth = 2*(axis g).length ∧
      (circuit g).outputWidth = 2 ∧ (circuit g).eval w = label (g, w) := by
  have inWidth : w.length = (ports g).inputs.length := by
    simp only [ports, makePorts, List.length_append, width]
    omega
  have outCount : (ports g).outputs.length = 2 := rfl
  have outWidth : (label (g, w)).length = (ports g).outputs.length := label_length (g, w)
  have computation := @Certificate.correct LabelInput (fun _ => Bits) labelInputEncoding
    (fun _ => Raw.encoding) label labelCertificate (g, w)
  change machine.ComputesInTimeAndSpace (labelInputEncoding.encode (g, w)) (label (g, w))
    (time.eval (labelInputEncoding.encode (g, w)).length) _ at computation
  have codeMachine : code.machine = machine := by unfold code; exact machineCode_eq _
  rw [inputEncoding_eq, ← codeMachine] at computation
  have correct := ProgramCircuit.build_correct code time (ports g) w (label (g, w)) inWidth outWidth _ computation
  simpa only [circuit, ← inWidth, width, outCount] using correct

ptime_encoding portsInputEncoding : Bits × List Unit
ptime_compile axis as axisProgram
ptime_compile makePorts

noncomputable def axisCertificate :
    @Certificate DiscreteBrouwer2D.Instance (fun _ => List Unit) DiscreteBrouwer2D.Instance.binaryEncoding
      (fun _ => unitPortsEncoding) axis := axisProgram_tm_certificate

noncomputable def circuitCertificate :
    @Certificate DiscreteBrouwer2D.Instance (fun _ => BooleanCircuit) DiscreteBrouwer2D.Instance.binaryEncoding
      (fun _ => BooleanCircuit.binaryEncoding) circuit := by
  let literal := BooleanCircuit.encodeAsBitListCertificate DiscreteBrouwer2D.Instance.binaryEncoding
    vertexEncoding vertexEncoding_eq
  let layout : PairInput vertexEncoding unitPortsEncoding :=
    PairInput.ofCanonical portsInputEncoding (by
      intro source width
      change constructor 0 (vertexEncoding.encode source ++ (unitPortsEncoding.encode width ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let prepare := (layout.adapt makePorts_tm_certificate).comp (PairCertificate.pair literal axisCertificate)
  exact (ProgramCircuit.buildCertificate (.ofCode code) time).comp prepare

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid
