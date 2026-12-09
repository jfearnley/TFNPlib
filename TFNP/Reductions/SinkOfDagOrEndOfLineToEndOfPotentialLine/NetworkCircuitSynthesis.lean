import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkCircuitBuilder
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkMachineInterface
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkWireCorrespondence
import TFNP.Reductions.LinearFixpointToEndOfLine.GridSynthesis

/-! # Boolean synthesis for the ranked network -/

namespace TFNP.PathCompression

open PTime PTime.Encoding PTime.TM TM.Runtime Turing BooleanCircuit MachineWindow LinearFixpoint

private noncomputable def networkTapes : Nat :=
  @Certificate.workTapes NetworkProgramInput (fun _ => Bits) networkProgramInputEncoding
    (fun _ => Raw.encoding) networkTransitionProgram networkRawCertificate

private noncomputable def networkStates : Nat :=
  @Certificate.states NetworkProgramInput (fun _ => Bits) networkProgramInputEncoding
    (fun _ => Raw.encoding) networkTransitionProgram networkRawCertificate

noncomputable def networkTime : PolynomialBound :=
  @Certificate.time NetworkProgramInput (fun _ => Bits) networkProgramInputEncoding
    (fun _ => Raw.encoding) networkTransitionProgram networkRawCertificate

private noncomputable def networkSpace : PolynomialBound :=
  @Certificate.space NetworkProgramInput (fun _ => Bits) networkProgramInputEncoding
    (fun _ => Raw.encoding) networkTransitionProgram networkRawCertificate

private noncomputable def networkMachine : MultiTapeTM networkTapes Bool (Fin networkStates) :=
  @Certificate.machine NetworkProgramInput (fun _ => Bits) networkProgramInputEncoding
    (fun _ => Raw.encoding) networkTransitionProgram networkRawCertificate

private noncomputable def networkCode : Code networkTapes (Fin networkStates) := machineCode networkMachine

noncomputable def networkStatic : GridCircuitData :=
  ⟨[],[],[],List.replicate networkStates (),List.replicate networkTapes (),networkCode.entry.val,machineDispatch networkCode⟩

def networkSourceData (x : Source) : GridSourceData :=
  (NetworkData.binaryEncoding.encode (networkData x),networkWireAxes x)

noncomputable def networkCircuitData (x : Source) : NetworkCircuitData :=
  completeNetworkData (networkStatic,networkSourceData x)

noncomputable def synthesizedNetwork (x : Source) : EndOfPotentialLine.Instance :=
  networkCircuitsWithClock (networkCircuitData x,CircuitClock.ticks networkTime (networkClockAxes (networkCircuitData x)))

private noncomputable def networkRunData (x : Source) (potential : Bool) : GridCircuitData :=
  if potential then (networkCircuitData x).2 else (networkCircuitData x).1

private noncomputable def networkCircuitFor (x : Source) (potential outgoing : Bool) : BooleanCircuit :=
  let y := gridCircuitsWithClock (networkRunData x potential,
    CircuitClock.ticks networkTime (networkClockAxes (networkCircuitData x)))
  if outgoing then y.successor else y.predecessor

private theorem networkRunData_wires (x : Source) (potential : Bool) :
    (networkRunData x potential).wireAxes = networkWireAxes x := by cases potential <;> rfl

private theorem networkRunData_axes (x : Source) (potential : Bool) :
    (networkRunData x potential).inputAxes = networkClockAxes (networkCircuitData x) := by
  cases potential
  · rfl
  · exact (completeNetworkData_sameWidth networkStatic (networkSourceData x)).symm

private theorem networkEncodedWidth (x : Source) (potential outgoing : Bool) (w : Bits)
    (width : w.length = (networkWireAxes x).length) :
    (networkRunData x potential).inputAxes.length =
      (networkProgramInputEncoding.encode (networkData x,potential,outgoing,w)).length := by
  have four (xs : List Unit) : (xs.flatMap (fun _ => [(),(),(),()])).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons _ tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]
      omega
  rw [networkProgramInput_eq]
  cases potential <;> cases outgoing <;>
    simp only [networkRunData,Bool.false_eq_true,↓reduceIte,networkCircuitData,completeNetworkData,
      completeGridCircuitData,networkSourceData,networkMode,networkPrefix,List.length_append,List.length_map,
      List.length_cons,List.length_nil,four,encodeBoolList_length,width] <;> omega

private theorem networkComputation (x : Source) (potential outgoing : Bool) (w : Bits) :
    let inBits := networkProgramInputEncoding.encode (networkData x,potential,outgoing,w)
    networkMachine.ComputesInTimeAndSpace inBits (networkTransitionProgram (networkData x,potential,outgoing,w))
      (networkTime.eval inBits.length) (networkSpace.eval inBits.length) :=
  @Certificate.correct NetworkProgramInput (fun _ => Bits) networkProgramInputEncoding
    (fun _ => Raw.encoding) networkTransitionProgram networkRawCertificate (networkData x,potential,outgoing,w)

attribute [local irreducible] networkStates networkTapes networkTime networkSpace networkMachine

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 2048 in
private theorem networkCircuitFor_correct (x : Source) (ready : Ready x) (potential outgoing : Bool) (w : Bits)
    (width : w.length = (networkWireAxes x).length) :
    let circuit := networkCircuitFor x potential outgoing
    let arity := (networkWireAxes x).length
    circuit.valid = true ∧ circuit.inputWidth = arity ∧ circuit.outputWidth = arity ∧
      circuit.eval w = networkTransitionProgram (networkData x,potential,outgoing,w) := by
  let data := networkRunData x potential
  let clock := CircuitClock.ticks networkTime (networkClockAxes (networkCircuitData x))
  let shape : Shape := ⟨data.inputAxes,data.states,data.tapes,clock ++ data.wireAxes⟩
  let stream := networkProgramInputEncoding.encode (networkData x,potential,outgoing,w)
  let value := networkTransitionProgram (networkData x,potential,outgoing,w)
  let stepper := machineCircuit (shape,networkCode.entry.val,machineDispatch networkCode,data.wireAxes)
  have streamWidth : stream.length = shape.input.length := (networkEncodedWidth x potential outgoing w width).symm
  have outputWidth : value.length = data.wireAxes.length := by
    rw [networkRunData_wires]
    exact networkTransitionProgram_length x ready potential outgoing w width
  have room : data.wireAxes.length ≤ shape.clock.length := by
    change _ ≤ (clock ++ data.wireAxes).length
    simp
  have nonempty : 0 < shape.clock.length := by
    apply lt_of_lt_of_le _ room
    rw [networkRunData_wires,networkWireAxes_length]
    simp [networkTicks]
  have ticks : networkTime.eval stream.length ≤ shape.clock.length := by
    change _ ≤ (clock++data.wireAxes).length
    have size : clock.length = networkTime.eval data.inputAxes.length := by
      rw [show clock.length = _ from CircuitClock.ticks_length ..,networkRunData_axes]
    rw [List.length_append,size,show data.inputAxes.length = stream.length from streamWidth.symm]
    exact Nat.le_add_right ..
  have runs : networkCode.machine.ComputesInTimeAndSpace stream value shape.clock.length (networkSpace.eval stream.length) := by
    have machineEq : networkCode.machine = networkMachine := machineCode_eq _
    rw [machineEq]
    obtain ⟨terminal,time,space⟩ := networkComputation x potential outgoing w
    exact ⟨terminal,time.mono ticks,space⟩
  have states : shape.states.length = networkStates := by cases potential <;> exact List.length_replicate ..
  have tapes : shape.tapes.length = networkTapes := by cases potential <;> exact List.length_replicate ..
  have simulated := shapeMachine shape networkCode states tapes stream value streamWidth data.wireAxes
    outputWidth room nonempty (networkSpace.eval stream.length) runs
  let front := wireListFormat (data.wireAxes,networkPrefix (networkData x) potential outgoing)
  have formatted := wireListFormat_correct data.wireAxes (networkPrefix (networkData x) potential outgoing) w
    (width.trans (congrArg List.length (networkRunData_wires x potential)).symm)
  have fed : front.eval w = stream := formatted.2.trans (networkProgramInput_eq _ _ _ _).symm
  have connects : front.outputWidth = stepper.inputWidth := by
    rw [← eval_length front w,fed,simulated.2.1]
  have circuit : networkCircuitFor x potential outgoing = front.plug stepper := by cases potential <;> cases outgoing <;> rfl
  change (networkCircuitFor x potential outgoing).valid = true ∧
    (networkCircuitFor x potential outgoing).inputWidth = _ ∧
    (networkCircuitFor x potential outgoing).outputWidth = _ ∧ (networkCircuitFor x potential outgoing).eval w = value
  rw [circuit]
  refine ⟨valid_plug _ _ formatted.1 simulated.1 connects,?_,?_,?_⟩
  · exact congrArg List.length (networkRunData_wires x potential)
  · simp only [plug,BooleanCircuit.outputWidth,List.length_map]
    exact simulated.2.2.1.trans (networkTransitionProgram_length x ready potential outgoing w width)
  · rw [eval_plug _ _ _ formatted.1 simulated.1 connects,fed]
    exact simulated.2.2.2

theorem synthesizedNetwork_transition (x : Source) (ready : Ready x) (outgoing : Bool) (w : Bits)
    (width : w.length = (networkWireAxes x).length) :
    let c := if outgoing then (synthesizedNetwork x).line.successor else (synthesizedNetwork x).line.predecessor
    c.valid = true ∧ c.inputWidth = (networkWireAxes x).length ∧ c.outputWidth = (networkWireAxes x).length ∧
      c.eval w = EncodedGraph.transition (finiteGraph x ready) (networkRepresentation x) outgoing w := by
  have sound := networkCircuitFor_correct x ready false outgoing w width
  have same : networkCircuitFor x false outgoing =
      (if outgoing then (synthesizedNetwork x).line.successor else (synthesizedNetwork x).line.predecessor) := by
    cases outgoing <;> rfl
  dsimp only at sound ⊢
  rw [networkTransitionProgram_eq x ready outgoing,same] at sound
  exact sound

theorem synthesizedNetwork_potential (x : Source) (ready : Ready x) (w : Bits)
    (width : w.length = (networkWireAxes x).length) :
    (synthesizedNetwork x).potential.valid = true ∧ (synthesizedNetwork x).potential.inputWidth = (networkWireAxes x).length ∧
      (synthesizedNetwork x).value w = EncodedGraph.potential (finiteGraph x ready) (networkRepresentation x) w := by
  obtain ⟨valid,widthIn,_,computed⟩ := networkCircuitFor_correct x ready true true w width
  change (synthesizedNetwork x).potential.eval w = _ at computed
  refine ⟨valid,widthIn,?_⟩
  unfold EndOfPotentialLine.Instance.value
  rw [computed]
  exact networkPotentialProgram_eq x ready true w

theorem synthesizedNetwork_start (x : Source) (ready : Ready x) :
    (synthesizedNetwork x).valid = true ∧ (synthesizedNetwork x).line.successor.inputWidth = (networkWireAxes x).length ∧
      (synthesizedNetwork x).line.zero = networkEncode x (finiteRoot x) := by
  let y := synthesizedNetwork x
  let zero := networkEncode x (finiteRoot x)
  let g := finiteGraph x ready
  let r := networkRepresentation x
  have width : zero.length = (networkWireAxes x).length := networkEncode_length _ _
  obtain ⟨sv,si,so,se⟩ := synthesizedNetwork_transition x ready true zero width
  obtain ⟨pv,pi,po,pe⟩ := synthesizedNetwork_transition x ready false zero width
  obtain ⟨rv,ri,re⟩ := synthesizedNetwork_potential x ready zero width
  have origin : y.line.zero = zero := by
    change y.line.successor.inputs.map (Function.const Unit false) = _
    rw [List.map_const,show y.line.successor.inputs.length = _ from si]
    exact (networkEncode_root x).symm
  obtain ⟨before,after,startRank⟩ := finiteGraph_start x ready
  change g.prev (finiteRoot x) = none at before
  change (g.next (finiteRoot x)).isSome = true at after
  have decoded : r.decode zero = some (finiteRoot x) := networkDecode_encode x _
  have stays : EncodedGraph.transition g r false zero = zero := by
    rw [EncodedGraph.transition,decoded]
    change (g.prev (finiteRoot x)).elim zero r.encode = zero
    rw [before,Option.elim_none]
  have moves : EncodedGraph.transition g r true zero ≠ zero := by
    rw [EncodedGraph.transition,decoded]
    change (g.next (finiteRoot x)).elim zero r.encode ≠ zero
    cases chosen : g.next (finiteRoot x) with
    | none => simp only [chosen,Option.isSome_none,Bool.false_eq_true] at after
    | some node =>
      simp only [Option.elim_some]
      intro same
      have eq : node = finiteRoot x := Option.some.inj ((r.decode_encode node).symm.trans (by rw [same]; exact decoded))
      have up := g.increase _ _ chosen
      rw [eq] at up
      exact (Nat.lt_irrefl _) up
  have startValue : EncodedGraph.potential g r zero = 0 := by
    simp only [EncodedGraph.potential,decoded,Option.map_some,Option.getD_some]
    exact startRank
  have line : y.line.valid = true := by
    simp only [EndOfLine.Instance.valid,BooleanCircuit.validSelfMap,Bool.and_eq_true,beq_iff_eq,
      Bool.not_eq_true',beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨⟨sv,si.trans so.symm⟩,⟨pv,pi.trans po.symm⟩⟩,si.trans pi.symm⟩,
      by rw [origin]; exact pe.trans stays⟩,by rw [origin]; exact fun eq => moves (se.symm.trans eq)⟩
  refine ⟨?_,si,origin⟩
  change y.valid = true
  simp only [EndOfPotentialLine.Instance.valid,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨line,rv⟩,ri.trans si.symm⟩,by rw [origin]; exact re.trans startValue⟩

end TFNP.PathCompression
