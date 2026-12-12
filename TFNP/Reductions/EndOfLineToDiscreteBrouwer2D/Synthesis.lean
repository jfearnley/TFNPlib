import TFNP.Reductions.EndOfLineToDiscreteBrouwer2D.Coloring
import TFNP.Data.Circuit.ProgramCircuit

/-! # Compile the clamped planar labeling to a Boolean circuit -/

namespace TFNP.EndOfLineToDiscreteBrouwer2D

open PTime PTime.Encoding PTime.TM PTime.TM.Runtime Turing BooleanCircuit DiscreteBrouwer2D

abbrev LabelInput := EndOfLine.Instance × Bits

ptime_encoding labelInputEncoding : LabelInput

private noncomputable def labelCertificate :
    @Certificate LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) planarLabel :=
  (Raw.deserializeBoolList vertexEncoding vertexEncoding_eq).comp
    (retypeCertificate planarLabel_tm_certificate id planarLabel (fun _ => rfl) (fun _ => rfl))

private def makePorts (input : Bits × List Unit) : ProgramCircuit.Ports :=
  let (bits, width) := input
  ⟨false :: bits, width ++ width, [(), ()]⟩

private def ports (x : EndOfLine.Instance) : ProgramCircuit.Ports :=
  makePorts (EndOfLine.Instance.binaryEncoding.encode x, axis x)

private def instanceOf (input : List Unit × BooleanCircuit) : DiscreteBrouwer2D.Instance :=
  ⟨input.1, input.2⟩

ptime_encoding portsInputEncoding : Bits × List Unit
ptime_encoding instanceInputEncoding : List Unit × BooleanCircuit
ptime_compile makePorts
ptime_compile instanceOf

private noncomputable def labelTapes : Nat :=
  @Certificate.workTapes LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) planarLabel labelCertificate

private noncomputable def labelStates : Nat :=
  @Certificate.states LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) planarLabel labelCertificate

private noncomputable def labelTime : PolynomialBound :=
  @Certificate.time LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) planarLabel labelCertificate

private noncomputable def labelMachine : MultiTapeTM labelTapes Bool (Fin labelStates) :=
  @Certificate.machine LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) planarLabel labelCertificate

private noncomputable def labelCode : Code labelTapes (Fin labelStates) :=
  machineCode labelMachine

noncomputable def build (x : EndOfLine.Instance) : DiscreteBrouwer2D.Instance :=
  ⟨axis x, ProgramCircuit.build (.ofCode labelCode) labelTime (ports x)⟩

private theorem inputEncoding_eq (x : EndOfLine.Instance) (w : Bits) :
    labelInputEncoding.encode (x, w) = (ports x).header ++ encodeList encodeBool w := by
  change constructor 0 (EndOfLine.Instance.binaryEncoding.encode x ++
    (vertexEncoding.encode w ++ [])) = _
  simp only [ports, makePorts, constructor, encodeNat_zero, vertexEncoding_eq,
    List.append_nil, List.cons_append, List.nil_append]

attribute [local irreducible] labelCertificate labelCode

private theorem labeling (x : EndOfLine.Instance) (w : Bits) (width : w.length = 2 * (axis x).length) :
    (build x).coloring.valid = true ∧ (build x).coloring.inputWidth = 2 * (axis x).length ∧
      (build x).coloring.outputWidth = 2 ∧ (build x).coloring.eval w = planarLabel (x, w) := by
  have usesPorts : w.length = (ports x).inputs.length := by
    simp only [ports, makePorts, List.length_append, width]
    omega
  have outWidth : (planarLabel (x, w)).length = (ports x).outputs.length := planarLabel_length _
  have computation := @Certificate.correct LabelInput (fun _ => Bits) labelInputEncoding
    (fun _ => Raw.encoding) planarLabel labelCertificate (x, w)
  change labelMachine.ComputesInTimeAndSpace (labelInputEncoding.encode (x, w))
    (planarLabel (x, w)) (labelTime.eval (labelInputEncoding.encode (x, w)).length) _ at computation
  have machine : labelCode.machine = labelMachine := by unfold labelCode; exact machineCode_eq _
  rw [inputEncoding_eq, ← machine] at computation
  have correct := ProgramCircuit.build_correct labelCode labelTime (ports x) w
    (planarLabel (x, w)) usesPorts outWidth _ computation
  have outputs : (ports x).outputs.length = 2 := rfl
  simpa only [build, ← usesPorts, width, outputs] using correct

theorem build_valid (x : EndOfLine.Instance) : (build x).valid = true := by
  obtain ⟨valid, inputs, outputs, _⟩ :=
    labeling x (List.replicate (2 * (axis x).length) false) (by simp)
  have positive : 0 < (axis x).length := by simp [axis]
  simp only [Instance.valid, show (build x).axis = axis x from rfl, positive, decide_true,
    valid, inputs, outputs, beq_self_eq_true, Bool.and_self]

theorem build_eval (x : EndOfLine.Instance) (w : Bits) (width : w.length = 2 * (build x).axis.length) :
    (build x).coloring.eval w = planarLabel (x, w) :=
  (labeling x w width).2.2.2

noncomputable def buildCertificate :
    @Certificate EndOfLine.Instance (fun _ => DiscreteBrouwer2D.Instance) EndOfLine.Instance.binaryEncoding
      (fun _ => DiscreteBrouwer2D.Instance.binaryEncoding) build := by
  let header := BooleanCircuit.encodeAsBitListCertificate EndOfLine.Instance.binaryEncoding
    vertexEncoding vertexEncoding_eq
  let axes : @Certificate EndOfLine.Instance (fun _ => List Unit) EndOfLine.Instance.binaryEncoding
      (fun _ => unitPortsEncoding) axis := axis_tm_certificate
  let portsInput : PairInput vertexEncoding unitPortsEncoding :=
    PairInput.ofCanonical portsInputEncoding (by
      intro header width
      change constructor 0 (vertexEncoding.encode header ++ (unitPortsEncoding.encode width ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let make := (portsInput.adapt makePorts_tm_certificate).comp (PairCertificate.pair header axes)
  let circuit := (ProgramCircuit.buildCertificate (.ofCode labelCode) labelTime).comp make
  let instanceInput : PairInput unitPortsEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical instanceInputEncoding (by
      intro width c
      change constructor 0 (unitPortsEncoding.encode width ++ (BooleanCircuit.binaryEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (instanceInput.adapt instanceOf_tm_certificate).comp (PairCertificate.pair axes circuit)

end TFNP.EndOfLineToDiscreteBrouwer2D
