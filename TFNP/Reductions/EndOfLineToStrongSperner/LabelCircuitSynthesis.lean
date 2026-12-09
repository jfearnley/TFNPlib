import TFNP.Reductions.EndOfLineToStrongSperner.LabelCircuitBuilder
import TFNP.Reductions.EndOfLineToStrongSperner.LabelWireCertificate
import TFNP.Reductions.LinearFixpointToEndOfLine.GridSynthesis

/-! # The generated circuit implements the folded labels on the unary grid -/

namespace TFNP.PlanarPath

open PTime PTime.Encoding PTime.TM TM.Runtime Turing BooleanCircuit MachineWindow

def foldedLabelAxes (x : EndOfLine.Instance) : List Unit := labelAxesOfSchedule (axisFoldSchedule (refinementSide x))

theorem foldedLabelAxes_length (x : EndOfLine.Instance) : (foldedLabelAxes x).length = labelArity x := by
  simp [foldedLabelAxes,labelAxesOfSchedule,labelArity,List.length_append]

private theorem labelArity_positive (x : EndOfLine.Instance) : 0 < labelArity x := by
  let d := (axisFoldSchedule (refinementSide x)).2.length
  change 0 < d+d+2
  omega

private noncomputable def labelWorkTapes : Nat :=
  @Certificate.workTapes LabelWireInput (fun _ => Bits) labelWireInputEncoding
    (fun _ => Raw.encoding) foldedWireLabel foldedWireLabelCertificate
private noncomputable def labelStates : Nat :=
  @Certificate.states LabelWireInput (fun _ => Bits) labelWireInputEncoding
    (fun _ => Raw.encoding) foldedWireLabel foldedWireLabelCertificate
noncomputable def labelTime : PolynomialBound :=
  @Certificate.time LabelWireInput (fun _ => Bits) labelWireInputEncoding
    (fun _ => Raw.encoding) foldedWireLabel foldedWireLabelCertificate
private noncomputable def labelSpace : PolynomialBound :=
  @Certificate.space LabelWireInput (fun _ => Bits) labelWireInputEncoding
    (fun _ => Raw.encoding) foldedWireLabel foldedWireLabelCertificate
private noncomputable def labelMachine : MultiTapeTM labelWorkTapes Bool (Fin labelStates) :=
  @Certificate.machine LabelWireInput (fun _ => Bits) labelWireInputEncoding
    (fun _ => Raw.encoding) foldedWireLabel foldedWireLabelCertificate
private noncomputable def labelCode : Code labelWorkTapes (Fin labelStates) := machineCode labelMachine

noncomputable def labelStatic : LabelCircuitData :=
  ⟨[],[],[],[],List.replicate labelStates (),List.replicate labelWorkTapes (),labelCode.entry.val,machineDispatch labelCode⟩

noncomputable def labelCircuitData (x : EndOfLine.Instance) : LabelCircuitData :=
  completeLabelCircuitData (labelStatic,(EndOfLine.Instance.binaryEncoding.encode x,foldedLabelAxes x))

noncomputable def synthesizedLabel (x : EndOfLine.Instance) : StrongSperner.Instance :=
  buildLabelCircuit (labelCircuitData x,CircuitClock.ticks labelTime (labelCircuitData x).encodedAxes)

private theorem labelComputation (x : EndOfLine.Instance) (input : Bits) :
    let stream := labelWireInputEncoding.encode (x,input)
    labelMachine.ComputesInTimeAndSpace stream (foldedWireLabel (x,input))
      (labelTime.eval stream.length) (labelSpace.eval stream.length) :=
  @Certificate.correct LabelWireInput (fun _ => Bits) labelWireInputEncoding
    (fun _ => Raw.encoding) foldedWireLabel foldedWireLabelCertificate (x,input)

private theorem encodedAxes_length (x : EndOfLine.Instance) (input : Bits) (width : input.length = 8*labelArity x) :
    (labelCircuitData x).encodedAxes.length = (labelWireInputEncoding.encode (x,input)).length := by
  have four (xs : List Unit) : (xs.flatMap (fun _ => [(),(),(),()])).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons a tail ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  change ((labelWirePrefix x).map (fun _ => ()) ++
    (labelWireAxes (foldedLabelAxes x)).flatMap (fun _ => [(),(),(),()]) ++ [()]).length = _
  rw [labelWireInput_eq]
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil,four,labelWireAxes_length,
    foldedLabelAxes_length,encodeBoolList_length,width]
  omega

attribute [local irreducible] labelStates labelWorkTapes labelTime labelSpace labelMachine

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
theorem synthesizedLabel_correct (x : EndOfLine.Instance) (input : Bits) (width : input.length = 8*labelArity x) :
    let circuit := (synthesizedLabel x).labeling
    circuit.valid = true ∧ circuit.inputWidth = 8*labelArity x ∧
      circuit.outputWidth = labelArity x ∧ circuit.eval input = foldedWireLabel (x,input) := by
  let data := labelCircuitData x
  let clock := CircuitClock.ticks labelTime data.encodedAxes
  let shape : Shape := ⟨data.encodedAxes,data.states,data.tapes,clock ++ data.axes⟩
  let stream := labelWireInputEncoding.encode (x,input)
  let value := foldedWireLabel (x,input)
  let stepper := machineCircuit (shape,labelCode.entry.val,machineDispatch labelCode,data.axes)
  have streamSize : stream.length = shape.input.length := (encodedAxes_length x input width).symm
  have outputSize : value.length = data.axes.length := (foldedWireLabel_length x input width).trans (foldedLabelAxes_length x).symm
  have room : data.axes.length ≤ shape.clock.length := by change _ ≤ (clock++data.axes).length; simp
  have axesPositive : 0 < data.axes.length := by
    change 0 < (foldedLabelAxes x).length
    exact (foldedLabelAxes_length x).symm ▸ labelArity_positive x
  have ticks : labelTime.eval stream.length ≤ shape.clock.length := by
    change _ ≤ (clock++data.axes).length
    rw [List.length_append,show clock.length = _ from CircuitClock.ticks_length ..,streamSize]
    exact Nat.le_add_right ..
  have machineEq : labelCode.machine = labelMachine := machineCode_eq _
  have runs : labelCode.machine.ComputesInTimeAndSpace stream value shape.clock.length (labelSpace.eval stream.length) := by
    rw [machineEq]
    obtain ⟨terminal,time,space⟩ := labelComputation x input
    exact ⟨terminal,time.mono ticks,space⟩
  have stateCount : shape.states.length = labelStates := List.length_replicate ..
  have tapeCount : shape.tapes.length = labelWorkTapes := List.length_replicate ..
  have simulated := LinearFixpoint.shapeMachine shape labelCode stateCount tapeCount stream value streamSize
    data.axes outputSize room (axesPositive.trans_le room) (labelSpace.eval stream.length) runs
  let front := wireListFormat (data.wires,data.encodedSource)
  have wireSize : data.wires.length = 8*labelArity x := by
    change (labelWireAxes (foldedLabelAxes x)).length = _
    rw [labelWireAxes_length,foldedLabelAxes_length]
  have format := wireListFormat_correct data.wires data.encodedSource input (width.trans wireSize.symm)
  have headStream : front.eval input = stream := by
    have h := format.2
    change front.eval input = labelWirePrefix x ++ encodeList encodeBool input at h
    rw [← labelWireInput_eq] at h
    exact h
  have connects : front.outputWidth = stepper.inputWidth := by
    rw [← eval_length front input,headStream,simulated.2.1]
  change (front.plug stepper).valid = true ∧ (front.plug stepper).inputWidth = 8*labelArity x ∧
    (front.plug stepper).outputWidth = labelArity x ∧ (front.plug stepper).eval input = value
  refine ⟨valid_plug _ _ format.1 simulated.1 connects,?_,?_,?_⟩
  · change data.wires.length = _
    exact wireSize
  · simp only [plug,BooleanCircuit.outputWidth,List.length_map]
    exact simulated.2.2.1.trans (foldedWireLabel_length x input width)
  · rw [eval_plug _ _ _ format.1 simulated.1 connects,headStream]
    exact simulated.2.2.2

theorem synthesizedLabel_valid (x : EndOfLine.Instance) : (synthesizedLabel x).valid = true := by
  let input := List.replicate (8*labelArity x) false
  obtain ⟨circuit,inputWidth,outputWidth,_⟩ := synthesizedLabel_correct x input (List.length_replicate ..)
  unfold StrongSperner.Instance.valid
  have axes : (synthesizedLabel x).axes.length = labelArity x := foldedLabelAxes_length x
  have side : (synthesizedLabel x).side.length = 8 := rfl
  simp [axes,side,circuit,inputWidth,outputWidth,labelArity_positive,Nat.mul_comm]

theorem synthesizedLabel_point (x : EndOfLine.Instance) (p : StrongSperner.Point)
    (valid : (synthesizedLabel x).validPoint p = true) :
    let g := synthesizedLabel x
    g.labeling.eval (p.flatMap g.thermometer) = foldedPathLabel (x,p.map List.length) := by
  let g := synthesizedLabel x
  have side : g.side.length = 8 := rfl
  have axes : g.axes.length = labelArity x := foldedLabelAxes_length x
  have point : p.length = labelArity x ∧ ∀ c ∈ p, c.length < 8 := by
    change g.validPoint p = true at valid
    simpa only [StrongSperner.Instance.validPoint,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
      decide_eq_true_eq,axes,side] using valid
  have wireCount (ps : List (List Unit)) : (ps.flatMap g.thermometer).length = 8*ps.length := by
    induction ps with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,StrongSperner.Instance.thermometer,List.length_map,List.length_range,side,
        List.length_cons,ih]
      omega
  have width : (p.flatMap g.thermometer).length = 8*labelArity x := (wireCount p).trans (congrArg (8*·) point.1)
  have computed := (synthesizedLabel_correct x (p.flatMap g.thermometer) width).2.2.2
  have coordinates := thermometerLengths_point g p side point.2
  have len : let d := (axisFoldSchedule (refinementSide x)).2.length; d+d ≤ (p.map List.length).length := by
    rw [List.length_map,point.1]
    let d := (axisFoldSchedule (refinementSide x)).2.length
    change d+d ≤ d+d+2
    omega
  change g.labeling.eval (p.flatMap g.thermometer) = _
  rw [computed,foldedWireLabel,labelCoordinates,coordinates,compactFoldedPathLabel_eq x _ len]

end TFNP.PlanarPath
