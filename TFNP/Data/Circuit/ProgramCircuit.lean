import TFNP.Data.Circuit.ClockTicks
import TFNP.Data.Circuit.MachineCompiler
import TFNP.Data.Circuit.WireListFormat
import TFNP.Core.ConstantCertificate
import PTime.TM.Raw.List

/-! # Compile a certified program with a fixed argument to a Boolean circuit -/

namespace TFNP.ProgramCircuit

open PTime PTime.Encoding PTime.TM PTime.TM.Runtime Turing BooleanCircuit MachineWindow

structure Ports where
  header : Bits
  inputs : List Unit
  outputs : List Unit
  deriving BinaryEncoding

structure Static where
  states : List Unit
  tapes : List Unit
  entry : Nat
  dispatch : BooleanCircuit
  deriving BinaryEncoding

def Ports.streamAxes (p : Ports) : List Unit :=
  p.header.map (fun _ => ()) ++ p.inputs.flatMap (fun _ => [(), (), (), ()]) ++ [()]

theorem Ports.stream_length (p : Ports) (w : Bits) (width : w.length = p.inputs.length) :
    (p.header ++ encodeList encodeBool w).length = p.streamAxes.length := by
  rw [List.length_append, encodeBoolList_length, width]
  have four (xs : List Unit) : (xs.flatMap (fun _ => [(), (), (), ()])).length = 4 * xs.length := by
    induction xs with
    | nil => rfl
    | cons _ rest ih => simp [ih, Nat.mul_succ]
  simp only [Ports.streamAxes, List.length_map, List.length_append, four, List.length_cons, List.length_nil]
  omega

abbrev BuildInput := Static × Ports × List Unit

def frontInput (input : BuildInput) : List Unit × Bits := (input.2.1.inputs, input.2.1.header)

def machineInput (input : BuildInput) : Shape × Nat × BooleanCircuit × List Unit :=
  let (fixed, ports, ticks) := input
  let shape : Shape := ⟨ports.streamAxes, fixed.states, fixed.tapes, ticks ++ () :: ports.outputs⟩
  (shape, fixed.entry, fixed.dispatch, ports.outputs)

private def plugPair (input : BooleanCircuit × BooleanCircuit) : BooleanCircuit := input.1.plug input.2

def buildWithClock (input : BuildInput) : BooleanCircuit :=
  plugPair (wireListFormat (frontInput input), machineCircuit (machineInput input))

ptime_encoding buildInputEncoding : BuildInput
ptime_encoding portsClockEncoding : Ports × List Unit
ptime_encoding plugPairEncoding : BooleanCircuit × BooleanCircuit
ptime_compile Ports.streamAxes
ptime_compile frontInput
ptime_compile machineInput
ptime_compile plugPair

private noncomputable def buildWithClockCertificate :
    @Certificate BuildInput (fun _ => BooleanCircuit) buildInputEncoding
      (fun _ => BooleanCircuit.binaryEncoding) buildWithClock := by
  let front := wireListFormat_tm_certificate.comp frontInput_tm_certificate
  let simulation := machineCircuit_tm_certificate.comp machineInput_tm_certificate
  let frame : PairInput BooleanCircuit.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical plugPairEncoding (by
      intro a b
      change constructor 0 (BooleanCircuit.binaryEncoding.encode a ++
        (BooleanCircuit.binaryEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt plugPair_tm_certificate).comp (PairCertificate.pair front simulation)

def build (fixed : Static) (time : PolynomialBound) (ports : Ports) : BooleanCircuit :=
  buildWithClock (fixed, ports, CircuitClock.ticks time ports.streamAxes)

noncomputable def buildCertificate (fixed : Static) (time : PolynomialBound) :
    @Certificate Ports (fun _ => BooleanCircuit) Ports.binaryEncoding
      (fun _ => BooleanCircuit.binaryEncoding) (build fixed time) := by
  let axes : @Certificate Ports (fun _ => List Unit) Ports.binaryEncoding
      (fun _ => CircuitClock.axisEncoding) Ports.streamAxes := Ports.streamAxes_tm_certificate
  let ticks := (CircuitClock.ticksCertificate time).comp axes
  let clocks : PairInput Ports.binaryEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical portsClockEncoding (by
      intro p clock
      change constructor 0 (Ports.binaryEncoding.encode p ++ (CircuitClock.axisEncoding.encode clock ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let plan := (clocks.adapt (Certificate.identity portsClockEncoding)).comp
    (PairCertificate.pair (Certificate.identity Ports.binaryEncoding) ticks)
  let frame : PairInput Static.binaryEncoding portsClockEncoding :=
    PairInput.ofCanonical buildInputEncoding (by
      intro s p
      change constructor 0 (Static.binaryEncoding.encode s ++ (portsClockEncoding.encode p ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt buildWithClockCertificate).comp
    (PairCertificate.pair (LinearFixpoint.constantCertificate Ports.binaryEncoding Static.binaryEncoding fixed) plan)

def Static.ofCode {states tapes : Nat} (code : Code tapes (Fin states)) : Static :=
  ⟨List.replicate states (), List.replicate tapes (), code.entry.val, machineDispatch code⟩

private theorem shapeMachine {states tapes : Nat} (s : Shape) (code : Code tapes (Fin states))
    (stateCount : s.states.length = states) (tapeCount : s.tapes.length = tapes)
    (input output : Bits) (inputWidth : input.length = s.input.length) (outputs : List Unit)
    (outputWidth : output.length = outputs.length) (room : outputs.length ≤ s.clock.length)
    (active : 0 < s.clock.length) (space : Nat)
    (runs : code.machine.ComputesInTimeAndSpace input output s.clock.length space) :
    (machineCircuit (s, code.entry.val, machineDispatch code, outputs)).valid = true ∧
      (machineCircuit (s, code.entry.val, machineDispatch code, outputs)).inputWidth = input.length ∧
      (machineCircuit (s, code.entry.val, machineDispatch code, outputs)).outputWidth = output.length ∧
      (machineCircuit (s, code.entry.val, machineDispatch code, outputs)).eval input = output := by
  subst states
  subst tapes
  exact machineCircuit_correct s code input output inputWidth outputs outputWidth room active space runs

theorem build_correct {states tapes : Nat} (code : Code tapes (Fin states))
    (time : PolynomialBound) (ports : Ports) (w out : Bits)
    (width : w.length = ports.inputs.length) (outWidth : out.length = ports.outputs.length)
    (space : Nat) (runs : code.machine.ComputesInTimeAndSpace (ports.header ++ encodeList encodeBool w) out
      (time.eval (ports.header ++ encodeList encodeBool w).length) space) :
    let c := build (.ofCode code) time ports
    c.valid = true ∧ c.inputWidth = ports.inputs.length ∧ c.outputWidth = ports.outputs.length ∧ c.eval w = out := by
  let ticks := CircuitClock.ticks time ports.streamAxes
  let s : Shape := ⟨ports.streamAxes, List.replicate states (), List.replicate tapes (), ticks ++ () :: ports.outputs⟩
  let stream := ports.header ++ encodeList encodeBool w
  have streamWidth : stream.length = s.input.length := ports.stream_length w width
  have room : ports.outputs.length ≤ s.clock.length := by simp [s]; omega
  have active : 0 < s.clock.length := by simp [s]
  have enough : time.eval stream.length ≤ s.clock.length := by
    change _ ≤ (ticks ++ () :: ports.outputs).length
    rw [streamWidth, List.length_append, CircuitClock.ticks_length]
    exact Nat.le_add_right ..
  let circuit := machineCircuit (s, code.entry.val, machineDispatch code, ports.outputs)
  have simulated := shapeMachine s code List.length_replicate List.length_replicate stream out
    streamWidth ports.outputs outWidth room active space ⟨runs.1, runs.2.1.mono enough, runs.2.2⟩
  let front := wireListFormat (ports.inputs, ports.header)
  have formatted := wireListFormat_correct ports.inputs ports.header w width
  have connect : front.outputWidth = circuit.inputWidth := by
    rw [← eval_length front w, formatted.2, simulated.2.1]
  change (front.plug circuit).valid = true ∧ _
  refine ⟨valid_plug _ _ formatted.1 simulated.1 connect, rfl, ?_, ?_⟩
  · have hw : (front.plug circuit).outputWidth = circuit.outputWidth := by simp [plug, BooleanCircuit.outputWidth]
    exact hw.trans (simulated.2.2.1.trans outWidth)
  · change (front.plug circuit).eval w = out
    rw [eval_plug _ _ _ formatted.1 simulated.1 connect, formatted.2]
    exact simulated.2.2.2

section Specialize

variable {α : Type} {enc : BinaryEncoding (α × Bits)} {run : α × Bits → Bits}

noncomputable def specialize (cert : @Certificate (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run)
    (ports : Ports) : BooleanCircuit :=
  let machine := @Certificate.machine (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run cert
  let time := @Certificate.time (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run cert
  build (.ofCode (machineCode machine)) time ports

noncomputable def specializeCertificate
    (cert : @Certificate (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run) :
    @Certificate Ports (fun _ => BooleanCircuit) Ports.binaryEncoding
      (fun _ => BooleanCircuit.binaryEncoding) (specialize cert) :=
  let machine := @Certificate.machine (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run cert
  let time := @Certificate.time (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run cert
  buildCertificate (.ofCode (machineCode machine)) time

theorem specialize_correct
    (cert : @Certificate (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run)
    (ports : Ports) (x : α) (w : Bits) (width : w.length = ports.inputs.length)
    (outputWidth : (run (x, w)).length = ports.outputs.length)
    (stream : enc.encode (x, w) = ports.header ++ encodeList encodeBool w) :
    let c := specialize cert ports
    c.valid = true ∧ c.inputWidth = ports.inputs.length ∧ c.outputWidth = ports.outputs.length ∧
      c.eval w = run (x, w) := by
  let machine := @Certificate.machine (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run cert
  let time := @Certificate.time (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run cert
  let space := @Certificate.space (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run cert
  have computation := @Certificate.correct (α × Bits) (fun _ => Bits) enc (fun _ => Raw.encoding) run cert (x, w)
  rw [stream] at computation
  apply build_correct (machineCode machine) time ports w _ width outputWidth
    (space.eval (ports.header ++ encodeList encodeBool w).length)
  rw [machineCode_eq]
  exact computation

end Specialize

def pairPorts (input : Bits × List Unit × List Unit) : Ports :=
  ⟨false :: input.1, input.2.1, input.2.2⟩

ptime_encoding pairPortsEncoding : Bits × List Unit × List Unit
ptime_encoding axesPairEncoding : List Unit × List Unit
ptime_compile pairPorts

noncomputable def pairPortsCertificate {α : Type} (enc : BinaryEncoding α) (inputs outputs : α → List Unit)
    (inputCert : @Certificate α (fun _ => List Unit) enc (fun _ => CircuitClock.axisEncoding) inputs)
    (outputCert : @Certificate α (fun _ => List Unit) enc (fun _ => CircuitClock.axisEncoding) outputs) :
    @Certificate α (fun _ => Ports) enc (fun _ => Ports.binaryEncoding)
      (fun x => pairPorts (enc.encode x, inputs x, outputs x)) := by
  let quoted := encodeAsBitListCertificate enc vertexEncoding vertex_encode
  let axes : PairInput CircuitClock.axisEncoding CircuitClock.axisEncoding :=
    PairInput.ofCanonical axesPairEncoding (by
      intro a b
      change constructor 0 (CircuitClock.axisEncoding.encode a ++ (CircuitClock.axisEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let axesCert := (axes.adapt (Certificate.identity axesPairEncoding)).comp
    (PairCertificate.pair inputCert outputCert)
  let frame : PairInput vertexEncoding axesPairEncoding :=
    PairInput.ofCanonical pairPortsEncoding (by
      intro bits axes
      change constructor 0 (vertexEncoding.encode bits ++ (axesPairEncoding.encode axes ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt pairPorts_tm_certificate).comp (PairCertificate.pair quoted axesCert)

end TFNP.ProgramCircuit
