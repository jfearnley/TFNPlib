import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.PackedBitsCorrect

/-! # The arithmetic program simulates every Boolean wire of a netlist -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open BooleanCircuit RegisterProgram PackedBits LinearFixpoint

theorem fetch_targets (d : Scratch) (ticks : List Unit) (step : Step) (mem : step ∈ fetch d ticks) :
    step.target = 5 ∨ step.target = d.index := by
  simp only [fetch, List.singleton_append, List.mem_cons, List.mem_append, List.mem_flatMap] at mem
  have leadingOnly (st : Step) (h : st ∈ readLeading d) : st.target = d.index := by
    simp only [readLeading, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl
  rcases mem with (rfl | ⟨k, _, h⟩) | h
  · exact Or.inl rfl
  · simp only [shift, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | rfl | rfl | rfl
    · exact Or.inr (leadingOnly _ h)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inr (leadingOnly _ h)

theorem wire_targets (n : Nat) (ticks : List Unit) (d : Scratch) (wire : Wire)
    (step : Step) (mem : step ∈ readWire n ticks d wire) :
    step.target = 5 ∨ step.target = d.index := by
  let i := match wire with
    | .input port => if port < n then port else ticks.length
    | .gate index => n + index
  change step ∈ (if i < ticks.length then fetch d (ticks.take i)
    else [⟨d.index, .constant Rational.zero⟩]) at mem
  split at mem
  · exact fetch_targets _ _ _ mem
  · obtain rfl := List.mem_singleton.mp mem
    exact Or.inr rfl

theorem preserves_wire (n : Nat) (ticks : List Unit) (d : Scratch) (wire : Wire)
    (s : State) (bound : InUnit s) (i : Nat) (inside : i < 8) (ne5 : i ≠ 5) (ned : i ≠ d.index) :
    run (readWire n ticks d wire) s i = s i :=
  run_preserves _ _ bound _ inside
    (fun st h e => (wire_targets n ticks d wire st h).elim (fun q => ne5 (e.symm.trans q))
      (fun q => ned (e.symm.trans q)))

private theorem read_by_index (s : State) (bound : InUnit s) (bits : Bits) (value : s 4 = packed bits)
    (ticks : List Unit) (same : ticks.length = bits.length) (d : Scratch) (i : Nat) :
    run (if i < ticks.length then fetch d (ticks.take i) else [⟨d.index, .constant Rational.zero⟩])
      s d.index = bitValue (bits[i]?.getD false) := by
  by_cases inside : i < ticks.length
  · rw [ite_eq_left inside, fetch_correct _ _ _ bound _ value]
    rw [List.length_take, min_eq_left inside.le]
  · rw [ite_eq_right inside, List.getElem?_eq_none (by omega)]
    have zero : clip 0 = 0 := clip_eq_of_inUnit (by decide) (by decide)
    cases d <;> simp [run, Step.run, Step.gateAt, Scratch.index, Gate.eval, bitValue, zero]

theorem readWire_correct (inputs values : Bits) (ticks : List Unit)
    (dimension : ticks.length = inputs.length + values.length) (d : Scratch) (wire : Wire)
    (s : State) (bound : InUnit s) (value : s 4 = packed (inputs ++ values)) :
    run (readWire inputs.length ticks d wire) s d.index = bitValue (wire.read inputs values) := by
  have size : ticks.length = (inputs ++ values).length := by simpa using dimension
  cases wire with
  | input i =>
    unfold readWire Wire.read
    by_cases inside : i < inputs.length
    · simp only [ite_eq_left inside]
      rw [read_by_index _ bound _ value _ size, List.getElem?_append_left inside]
    · simp only [ite_eq_right inside]
      rw [read_by_index _ bound _ value _ size, List.getElem?_eq_none size.ge,
        List.getElem?_eq_none (Nat.le_of_not_lt inside)]
  | gate i =>
    unfold readWire Wire.read
    rw [read_by_index _ bound _ value _ size, List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left]

private theorem weight_eq (ticks : List Unit) :
    (⟨1, powerFor (4, () :: ticks)⟩ : Rational).toRat = 1 / 4^(ticks.length+1) := by
  rw [Rational.toRat_eq_div, powerFor_eq]
  simp [Nat.cast_pow]

theorem appendBit_correct (ticks : List Unit) (s : State) (bound : InUnit s)
    (bits : Bits) (b : Bool) (seen : ticks.length = bits.length)
    (value : s 4 = packed bits) (scratch : Nat) (inside : scratch < 8) (different : scratch ≠ 4)
    (input : s scratch = bitValue b) :
    run (appendBit ticks scratch) s 4 = packed (bits ++ [b]) := by
  let w : Rat := bitValue b / 4^(bits.length+1)
  have term : (1 / (4^(bits.length+1) : Rat)) * bitValue b = w := by dsimp [w]; ring
  have first : clip w = w := by
    have den : (1 : Rat) ≤ (4 : Rat)^(bits.length+1) := one_le_pow₀ (by decide)
    cases b
    · simp [w, bitValue, clip]
    · apply clip_eq_of_inUnit
      · simp [w, bitValue]
      · simpa [w, bitValue] using (div_le_one (by positivity : (0 : Rat) < (4 : Rat)^(bits.length+1))).mpr den
  have full := packed_bounds (bits ++ [b])
  have last : clip (packed bits + w) = packed (bits ++ [b]) := by
    rw [packed_snoc] at full ⊢
    exact clip_eq_of_inUnit full.1 (by linarith [full.2])
  simp only [appendBit, run, List.foldl_cons, List.foldl_nil, Step.run,
    show 4 < 8 by decide, ↓reduceIte, Step.gateAt, beq_self_eq_true, Gate.eval]
  have kept : clip (packed bits) = packed bits := value ▸ clip_eq_of_inUnit (bound 4).1 (bound 4).2
  simp only [beq_iff_eq, different, ↓reduceIte, inside, value, kept, weight_eq, seen, input, term, first]
  exact last

theorem appendBit_preserves (ticks : List Unit) (s : State) (bound : InUnit s)
    (scratch i : Nat) (inside : i < 8) (noPack : i ≠ 4) (noScratch : i ≠ scratch) :
    run (appendBit ticks scratch) s i = s i := by
  apply run_preserves _ _ bound _ inside
  intro step mem
  simp only [appendBit, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact noScratch.symm
  · exact noPack.symm

private theorem noTarget {s : State} (bound : InUnit s) {steps : Program}
    {i : Nat} (inside : i < 8) (unused : ∀ step ∈ steps, step.target ≠ i) :
    run steps s i = s i := run_preserves steps s bound i inside unused

theorem evaluateGate_correct (inputs values : Bits) (clock : List Unit)
    (dimension : clock.length = inputs.length + values.length) (gate : NandGate)
    (s : State) (bound : InUnit s) (value : s 4 = packed (inputs ++ values)) :
    run (evaluateGate (inputs.length, clock, gate)) s 4 =
      packed (inputs ++ (values ++ [gate.eval inputs values])) := by
  have size : clock.length = (inputs ++ values).length := by simpa using dimension
  have clipOne : clip 1 = 1 := clip_eq_of_inUnit (by decide) (by decide)
  cases gate with
  | invert wire =>
    let t := run (readWire inputs.length clock .first wire) s
    let ops : Program := [⟨7, .constant Rational.one⟩, ⟨6, .sub 7 6⟩]
    let u := run ops t
    have tb : InUnit t := run_inUnit _ _ bound
    have ub := run_inUnit ops t tb
    have tp : t 4 = packed (inputs ++ values) :=
      (preserves_wire _ _ _ _ _ bound 4 (by decide) (by decide) (by decide)).trans value
    have up : u 4 = packed (inputs ++ values) :=
      (noTarget tb (by decide) (by simp [ops])).trans tp
    have digit : t 6 = bitValue (wire.read inputs values) :=
      readWire_correct _ _ _ dimension _ _ _ bound value
    have next : u 6 = bitValue (!(wire.read inputs values)) := by
      cases bit : wire.read inputs values <;>
        norm_num [u, ops, run, Step.run, Step.gateAt, Gate.eval, clipOne,
          digit, bit, bitValue, clip]
    change run ((readWire inputs.length clock .first wire ++ ops) ++ appendBit clock 6) s 4 = _
    rw [run_append, run_append, ← List.append_assoc]
    exact appendBit_correct clock u ub _ _ size up 6 (by decide) (by decide) next
  | nand left right =>
    let t := run (readWire inputs.length clock .first left) s
    let u := run (readWire inputs.length clock .second right) t
    let ops : Program :=
      [⟨5, .constant Rational.one⟩, ⟨6, .sub 5 6⟩, ⟨7, .sub 5 7⟩, ⟨6, .add 6 7⟩]
    let next := run ops u
    have tb : InUnit t := run_inUnit _ _ bound
    have ub : InUnit u := run_inUnit _ _ tb
    have nb := run_inUnit ops u ub
    have tp : t 4 = packed (inputs ++ values) :=
      (preserves_wire _ _ _ _ _ bound 4 (by decide) (by decide) (by decide)).trans value
    have up : u 4 = packed (inputs ++ values) :=
      (preserves_wire _ _ _ _ _ tb 4 (by decide) (by decide) (by decide)).trans tp
    have np : next 4 = packed (inputs ++ values) :=
      (noTarget ub (by decide) (by simp [ops])).trans up
    have bitL : u 6 = bitValue (left.read inputs values) :=
      (preserves_wire _ _ _ _ _ tb 6 (by decide) (by decide) (by decide)).trans
        (readWire_correct _ _ _ dimension _ _ _ bound value)
    have bitR : u 7 = bitValue (right.read inputs values) :=
      readWire_correct _ _ _ dimension _ _ _ tb tp
    have output : next 6 = bitValue (!(left.read inputs values && right.read inputs values)) := by
      cases l : left.read inputs values <;> cases r : right.read inputs values <;>
        norm_num [next, ops, run, Step.run, Step.gateAt, Gate.eval, clipOne,
          bitL, bitR, l, r, bitValue, clip]
    change run (((readWire inputs.length clock .first left ++ readWire inputs.length clock .second right) ++
      ops) ++ appendBit clock 6) s 4 = _
    rw [run_append, run_append, run_append, ← List.append_assoc]
    exact appendBit_correct clock next nb _ _ size np 6 (by decide) (by decide) output

theorem evaluateGates_correct (inputs values : Bits) (clock : List Unit) (gates : List NandGate)
    (dimension : clock.length = inputs.length + values.length)
    (s : State) (bound : InUnit s) (value : s 4 = packed (inputs ++ values)) :
    run (evaluateGates inputs.length clock gates) s 4 = packed (inputs ++ NandGate.evalGates inputs values gates) := by
  induction gates generalizing values clock s with
  | nil => exact value
  | cons gate rest ih =>
    rw [evaluateGates, run_append, NandGate.evalGates]
    have width : (() :: clock).length = inputs.length + (values ++ [gate.eval inputs values]).length := by
      simp [dimension, Nat.add_assoc]
    exact ih _ _ width _ (run_inUnit _ _ bound) (evaluateGate_correct _ _ _ dimension _ _ bound value)

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
