import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.LayerEquations

/-! # All arithmetic source registers lie in the eight-register window -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open RegisterProgram PackedBits BooleanCircuit GateGame

def InRange (p : Program) : Prop := ∀ step ∈ p, GateInRange step.gate

@[simp] theorem inRange_append (a b : Program) : InRange (a ++ b) ↔ InRange a ∧ InRange b := by
  simp only [InRange, List.mem_append, or_imp, forall_and]

private theorem fetch_inRange (d : Scratch) (clock : List Unit) : InRange (fetch d clock) := by
  have leading : InRange (readLeading d) := by
    cases d <;> simp [InRange, readLeading, Scratch.index, GateInRange]
  have shifted : InRange (shift d) := by
    unfold shift
    rw [inRange_append]
    refine ⟨leading, ?_⟩
    cases d <;> simp [InRange, Scratch.index, GateInRange]
  simp only [fetch, inRange_append]
  refine ⟨⟨by simp [InRange, GateInRange], ?_⟩, leading⟩
  intro st mem
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp mem
  exact shifted st h

private theorem wire_inRange (n : Nat) (clock : List Unit) (d : Scratch) (wire : Wire) :
    InRange (readWire n clock d wire) := by
  let i := match wire with
    | .input port => if port < n then port else clock.length
    | .gate index => n + index
  change InRange (if i < clock.length then fetch d (clock.take i)
    else [⟨d.index, .constant Rational.zero⟩])
  split
  · exact fetch_inRange _ _
  · simp [InRange, GateInRange]

private theorem pack_inRange (ticks : List Unit) (i : Nat) (inside : i < 8) :
    InRange (appendBit ticks i) := by
  simp [InRange, appendBit, GateInRange, inside]

private theorem gate_inRange (n : Nat) (clock : List Unit) (gate : NandGate) :
    InRange (evaluateGate (n,clock,gate)) := by
  cases gate
  · simp only [evaluateGate, inRange_append, wire_inRange, true_and]
    exact ⟨by simp [InRange, GateInRange], pack_inRange _ _ (by decide)⟩
  · simp only [evaluateGate, inRange_append, wire_inRange, true_and]
    exact ⟨by simp [InRange, GateInRange], pack_inRange _ _ (by decide)⟩

private theorem net_inRange (c : NandNetlist) : InRange (evaluateNet c) := by
  unfold evaluateNet
  generalize c.inputs.length = n
  generalize c.inputs = clock
  generalize c.gates = gates
  induction gates generalizing clock with
  | nil => simp [evaluateGates, InRange]
  | cons step rest ih =>
    simp only [evaluateGates, inRange_append]
    exact ⟨gate_inRange _ _ _, ih _⟩

private theorem digit_inRange (amp : Nat) (clock : List Unit) :
    InRange (takeDigit (amp,clock)) := by
  simp only [takeDigit, inRange_append]
  exact ⟨by simp [InRange, GateInRange], pack_inRange _ _ (by decide)⟩

private theorem digits_inRange (amp : Nat) (clock rest : List Unit) :
    InRange (readDigits amp clock rest) := by
  induction rest generalizing clock with
  | nil => simp [readDigits, InRange]
  | cons head tail ih =>
    simp only [readDigits, inRange_append]
    exact ⟨digit_inRange _ _, ih _⟩

private theorem axis_inRange (width : List Unit) (coord amp : Nat) (clock : List Unit) (valid : coord < 8) :
    InRange (readAxis (width,coord,amp,clock)) := by
  simp only [readAxis, inRange_append]
  exact ⟨by simp [InRange, GateInRange, valid], digits_inRange _ _ _⟩

private theorem inputs_inRange (axis : List Unit) (amp : Nat) :
    InRange (readSample axis amp) := by
  simp only [readSample, inRange_append]
  exact ⟨⟨by simp [InRange, GateInRange], axis_inRange _ _ _ _ (by decide)⟩,
    axis_inRange _ _ _ _ (by decide)⟩

private theorem sample_inRange (axis : List Unit) (net : NandNetlist) (side : Nat) :
    InRange (sample (axis,net,side)) := by
  simp only [sample, inRange_append, accumulate, readSignals]
  exact ⟨⟨⟨by simp [nextSample, InRange, GateInRange], inputs_inRange _ _⟩, net_inRange _⟩,
    ⟨⟨wire_inRange _ _ _ _, wire_inRange _ _ _ _⟩, by simp [applySignals, InRange, GateInRange]⟩⟩

theorem compile_inRange (axis : List Unit) (net : NandNetlist) : InRange (compile (axis,net)) := by
  simp only [compile, inRange_append]
  refine ⟨⟨⟨by simp [resetScratch, InRange, GateInRange], by simp [prepare, InRange, GateInRange]⟩, ?_⟩,
    by simp [finish, InRange, GateInRange]⟩
  intro st h
  obtain ⟨i, _, mem⟩ := List.mem_flatMap.mp h
  exact sample_inRange _ _ _ st mem

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
