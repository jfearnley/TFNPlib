import TFNP.Data.Circuit.Parallel

/-! # Selecting one of two equal-width circuit outputs -/

namespace TFNP.BooleanCircuit

def choose (test yes no : BooleanCircuit) : BooleanCircuit :=
  let base := (test.parallel yes).parallel no
  let yesPins := (base.outputs.drop 1).take yes.outputWidth
  let noPins := base.outputs.drop (yes.outputWidth + 1)
  base.emitSelectors (base.outputs.headD 0) yesPins noPins

theorem choose_correct (test yes no : BooleanCircuit) (v : Bits) (t : Bool)
    (tv : test.valid = true) (yv : yes.valid = true) (nv : no.valid = true)
    (yt : test.inputWidth = yes.inputWidth) (nt : test.inputWidth = no.inputWidth)
    (width : v.length = test.inputWidth) (same : yes.outputWidth = no.outputWidth)
    (flag : test.eval v = [t]) :
    (choose test yes no).valid = true ∧
      (choose test yes no).inputWidth = test.inputWidth ∧
      (choose test yes no).outputWidth = yes.outputWidth ∧
      (choose test yes no).eval v = if t then yes.eval v else no.eval v := by
  let base := (test.parallel yes).parallel no
  let pins := base.outputs
  let isTrue := pins.headD 0
  let y := (pins.drop 1).take yes.outputWidth
  let n := pins.drop (yes.outputWidth + 1)
  have first := parallel_correct test yes v tv yv yt width
  have second := parallel_correct (test.parallel yes) no v first.1 nv nt width
  have outcome : base.eval v = t :: yes.eval v ++ no.eval v := by
    rw [show base = (test.parallel yes).parallel no from rfl, second.2, first.2, flag]
    rfl
  have head : ∃ hd tl, pins = hd :: tl := by
    cases eq : pins with
    | nil =>
      change pins.map (readWire (base.wires v)) = _ at outcome
      simp [eq] at outcome
    | cons hd tl => exact ⟨hd, tl, rfl⟩
  obtain ⟨hd, tl, pinEq⟩ := head
  have groups : readWire (base.wires v) hd = t ∧
      tl.map (readWire (base.wires v)) = yes.eval v ++ no.eval v := by
    change pins.map (readWire (base.wires v)) = _ at outcome
    rw [pinEq, List.map_cons] at outcome
    exact List.cons.inj outcome
  have bounds (i : Nat) (hi : i ∈ pins) : i < base.gates.length :=
    pins_bounded _ second.1 _ hi
  have hasFlag : isTrue < base.gates.length := bounds _ (by simp [isTrue, pinEq])
  have yesBound (i : Nat) (h : i ∈ y) : i < base.gates.length :=
    bounds _ (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have noBound (i : Nat) (h : i ∈ n) : i < base.gates.length :=
    bounds _ (List.mem_of_mem_drop h)
  have yesRead : y.map (readWire (base.wires v)) = yes.eval v := by
    unfold y
    rw [pinEq, List.drop_succ_cons, List.drop_zero, List.map_take, groups.2]
    rw [← yes.eval_length v, List.take_left]
  have noRead : n.map (readWire (base.wires v)) = no.eval v := by
    unfold n
    rw [pinEq, List.drop_succ_cons, List.map_drop, groups.2, ← yes.eval_length v, List.drop_left]
  have yWidth := congrArg List.length yesRead
  have nWidth := congrArg List.length noRead
  simp only [List.length_map, eval_length] at yWidth nWidth
  have outWidth : (base.emitSelectors isTrue y n).outputWidth = yes.outputWidth := by
    change ((List.range (selectors isTrue y n).length).map _).length = _
    rw [List.length_map, List.length_range]
    simp [selectors, yWidth, nWidth, same]
  refine ⟨emitSelectors_valid _ _ _ _ second.1 hasFlag yesBound noBound, rfl, outWidth, ?_⟩
  change (base.emitSelectors isTrue y n).eval v = _
  rw [emitSelectors_eval _ _ _ _ _ hasFlag yesBound noBound (yWidth.trans (same.trans nWidth.symm)),
    yesRead, noRead, show isTrue = hd by simp [isTrue, pinEq], groups.1]

def zeroFor (ports : List Unit) : BooleanCircuit :=
  ⟨ports, [.const false], ports.map (fun _ => 0)⟩

theorem zeroFor_valid (ports : List Unit) : (zeroFor ports).valid = true := by
  simp [zeroFor, valid, validGates, BooleanGate.ready]

theorem zeroFor_eval (ports : List Unit) (v : Bits) :
    (zeroFor ports).eval v = ports.map (fun _ => false) := by
  simp [zeroFor, eval, evalGates, BooleanGate.eval]

@[simp] theorem zeroFor_width (ports : List Unit) :
    (zeroFor ports).outputWidth = ports.length := by simp [zeroFor, outputWidth]

end TFNP.BooleanCircuit
