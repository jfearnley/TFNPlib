import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.SampleCoordinates

/-! # The sampled colors agree with the labeling circuit on good samples -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open RegisterProgram PackedBits BooleanCircuit Kuhn

def TargetsFrom (p : Program) (lower : Nat) : Prop :=
  ∀ st ∈ p, lower ≤ st.target

@[simp] theorem targets_append (p q : Program) (lower : Nat) :
    TargetsFrom (p ++ q) lower ↔ TargetsFrom p lower ∧ TargetsFrom q lower := by
  simp only [TargetsFrom, List.mem_append, or_imp, forall_and]

theorem preserves_below {p : Program} {s : State} (bounds : InUnit s) {i lower : Nat}
    (inside : i < 8) (below : i < lower) (targets : TargetsFrom p lower) : run p s i = s i :=
  run_preserves _ _ bounds i inside (fun st h eq => by have := targets st h; omega)

private theorem target_digit (amp : Nat) (clock : List Unit) : TargetsFrom (takeDigit (amp,clock)) 4 := by
  unfold takeDigit
  rw [targets_append]
  simp [TargetsFrom, appendBit]

private theorem target_digits (amp : Nat) (clock rest : List Unit) : TargetsFrom (readDigits amp clock rest) 4 := by
  induction rest generalizing clock with
  | nil => simp [readDigits, TargetsFrom]
  | cons head rest ih =>
    simp only [readDigits, targets_append]
    exact ⟨target_digit amp clock, ih _⟩

private theorem target_axis (axis : List Unit) (c amp : Nat) (seen : List Unit) :
    TargetsFrom (readAxis (axis,c,amp,seen)) 4 := by
  unfold readAxis
  rw [targets_append]
  exact ⟨by simp [TargetsFrom], target_digits amp seen axis⟩

theorem target_sample_inputs (axis : List Unit) (amp : Nat) : TargetsFrom (readSample axis amp) 4 := by
  unfold readSample
  simp only [targets_append]
  exact ⟨⟨by simp [TargetsFrom], target_axis _ _ _ _⟩, target_axis _ _ _ _⟩

theorem target_wire (n : Nat) (clock : List Unit) (d : Scratch) (w : Wire) :
    TargetsFrom (readWire n clock d w) 4 := by
  intro st h
  rcases wire_targets n clock d w st h with eq | eq
  · omega
  · cases d <;> simp [eq, Scratch.index]

private theorem target_evaluate_gate (n : Nat) (clock : List Unit) (gate : NandGate) :
    TargetsFrom (evaluateGate (n,clock,gate)) 4 := by
  cases gate
  · simp only [evaluateGate, targets_append]
    exact ⟨⟨target_wire _ _ _ _, by simp [TargetsFrom]⟩, by simp [TargetsFrom, appendBit]⟩
  · simp only [evaluateGate, targets_append]
    exact ⟨⟨⟨target_wire _ _ _ _, target_wire _ _ _ _⟩, by simp [TargetsFrom]⟩,
      by simp [TargetsFrom, appendBit]⟩

theorem target_evaluate (c : NandNetlist) : TargetsFrom (evaluateNet c) 4 := by
  unfold evaluateNet
  generalize c.inputs.length = n
  generalize c.inputs = clock
  generalize c.gates = gates
  induction gates generalizing clock with
  | nil => simp [evaluateGates, TargetsFrom]
  | cons gate rest ih =>
    simp only [evaluateGates, targets_append]
    exact ⟨target_evaluate_gate _ _ _, ih _⟩

theorem target_readSignals (c : NandNetlist) : TargetsFrom (readSignals c) 4 := by
  unfold readSignals
  simp only [targets_append]
  exact ⟨target_wire _ _ _ _, target_wire _ _ _ _⟩

private theorem readAxis_correct (axis : List Unit) (side coord : Nat)
    (seen : List Unit) (s : State) (bound : InUnit s) (m : Nat) (f : Rat)
    (sideBound : 2^axis.length ≤ side) (width : m < 2^axis.length) (lo : 0 ≤ f) (hi : f ≤ 39/40)
    (digits : Bits) (count : seen.length = digits.length) (packedBefore : s 4 = packed digits)
    (coordinate : s coord = ((m : Rat) + f) / 2^axis.length) :
    run (readAxis (axis,coord,40*side,seen)) s 4 = packed (digits ++ highBits axis.length m) := by
  let t := run [⟨5, .copy coord⟩] s
  have pos : t 5 = s coord := by
    simp [t, run, Step.run, Step.gateAt, Gate.eval, clip_eq_of_inUnit (bound coord).1 (bound coord).2]
  have prev : t 4 = s 4 := run_preserves _ _ bound _ (by decide) (by simp)
  change run ([⟨5, .copy coord⟩] ++ readDigits (40*side) seen axis) s 4 = _
  rw [run_append]
  exact readDigits_correct axis seen t (run_inUnit _ _ bound) side m sideBound width f lo hi digits count
    (prev.trans packedBefore) (pos.trans coordinate)

theorem readSample_correct (axis : List Unit) (side : Nat) (s : State) (bounds : InUnit s)
    (scale : side = 2^axis.length) (mx my : Nat) (fx fy : Rat)
    (hx : mx < side) (hy : my < side) (lx : 0 ≤ fx) (ly : 0 ≤ fy) (ux : fx ≤ 39/40) (uy : fy ≤ 39/40)
    (x : s 0 = ((mx : Rat) + fx) / side) (y : s 1 = ((my : Rat) + fy) / side) :
    run (readSample axis (40*side)) s 4 = packed (highBits axis.length mx ++ highBits axis.length my) := by
  let zero : Program := [⟨4, .constant Rational.zero⟩]
  let t := run zero s
  let xAxis := readAxis (axis, 0, 40*side, [])
  let u := run xAxis t
  have tBound : InUnit t := run_inUnit _ _ bounds
  have uBound : InUnit u := run_inUnit _ _ tBound
  have packedZero : t 4 = packed [] := by norm_num [t, zero, run, Step.run, Step.gateAt, Gate.eval, clip, packed]
  have xExact : t 0 = ((mx : Rat) + fx)/2^axis.length := by
    have kept : t 0 = s 0 := run_preserves _ _ bounds _ (by decide) (by simp [zero])
    rw [kept, x, scale]
    simp
  have yExact : u 1 = ((my : Rat) + fy)/2^axis.length := by
    have keptU : u 1 = t 1 := preserves_below tBound (by decide) (by decide) (target_axis _ _ _ _)
    have keptT : t 1 = s 1 := run_preserves _ _ bounds _ (by decide) (by simp [zero])
    rw [keptU, keptT, y, scale]
    simp
  have packedX : u 4 = packed (highBits axis.length mx) := by
    simpa using readAxis_correct axis side 0 [] t tBound mx fx scale.ge
      (scale ▸ hx) lx ux [] rfl packedZero xExact
  change run ((zero ++ xAxis) ++ readAxis (axis,1,40*side,axis)) s 4 = _
  rw [run_append, run_append]
  exact readAxis_correct axis side 1 axis u uBound my fy scale.ge
    (scale ▸ hy) ly uy _ (highBits_length _ _).symm packedX yExact

theorem evaluateNet_correct (c : NandNetlist) (input : Bits) (fits : input.length = c.inputs.length)
    (s : State) (bounds : InUnit s) (data : s 4 = packed input) :
    run (evaluateNet c) s 4 = packed (input ++ NandGate.evalGates input [] c.gates) := by
  simpa only [evaluateNet, fits] using
    evaluateGates_correct input [] c.inputs c.gates (by simp [fits]) s bounds (by simpa using data)

theorem readSignals_correct (c : NandNetlist) (input : Bits) (fits : input.length = c.inputs.length)
    (s : State) (bounds : InUnit s) (data : s 4 = packed (input ++ NandGate.evalGates input [] c.gates)) :
    let r := run (readSignals c) s
    r 6 = bitValue ((c.eval input)[0]?.getD false) ∧
    r 7 = bitValue ((c.eval input)[1]?.getD false) := by
  let values := NandGate.evalGates input [] c.gates
  let ticks := c.inputs ++ c.gates.map (fun _ => ())
  let left := c.outputs[0]?.getD (.input c.inputs.length)
  let right := c.outputs[1]?.getD (.input c.inputs.length)
  have clock : ticks.length = input.length + values.length := by
    simp [ticks, values, fits, NandGate.evalGates_length]
  have eqRead (k : Nat) :
      (c.outputs[k]?.getD (.input c.inputs.length)).read input values =
        (c.eval input)[k]?.getD false := by
    unfold NandNetlist.eval
    rw [List.getElem?_map]
    cases atWire : c.outputs[k]?
    · simp [Wire.read, List.getElem?_eq_none fits.le]
    · rfl
  let t := run (readWire c.inputs.length ticks .first left) s
  simp only [readSignals, run_append]
  change run (readWire c.inputs.length ticks .second right) t 6 = _ ∧
    run (readWire c.inputs.length ticks .second right) t 7 = _
  have bounded : InUnit t := run_inUnit _ _ bounds
  have packedT : t 4 = packed (input ++ values) :=
    (preserves_wire _ _ _ _ _ bounds 4 (by decide) (by decide) (by decide)).trans data
  have leftEq : t 6 = bitValue (left.read input values) := by
    simpa only [fits, t, Scratch.index] using readWire_correct _ _ _ clock .first left _ bounds data
  have rightEq : run (readWire c.inputs.length ticks .second right) t 7 = bitValue (right.read input values) := by
    simpa only [fits, Scratch.index] using readWire_correct _ _ _ clock .second right _ bounded packedT
  rw [preserves_wire _ _ _ _ _ bounded 6 (by decide) (by decide) (by decide), leftEq, rightEq]
  rw [show left.read input values = _ from eqRead 0, show right.read input values = _ from eqRead 1]
  simp

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
