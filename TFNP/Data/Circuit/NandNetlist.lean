import TFNP.Data.Circuit.Nand

/-! # Emitting NAND formulas as netlists with stable wire references -/

namespace TFNP.BooleanCircuit

open PTime.Encoding

inductive NandGate where
  | invert (argument : Wire)
  | nand (left right : Wire)
  deriving Repr, DecidableEq, BinaryEncoding

def NandGate.eval (inputs values : Bits) : NandGate → Bool
  | .invert a => !(a.read inputs values)
  | .nand a b => !(a.read inputs values && b.read inputs values)

def NandGate.evalGates (inputs values : Bits) : List NandGate → Bits
  | [] => values
  | next :: rest => evalGates inputs (values ++ [next.eval inputs values]) rest

def Wire.readyAt (wire : Wire) (position : Nat) : Prop :=
  match wire with
  | .input _ => True
  | .gate i => i < position

def NandFormula.readyAt (formula : NandFormula) (position : Nat) : Prop :=
  match formula with
  | .wire w => w.readyAt position
  | .invert a => a.readyAt position
  | .nand a b => a.readyAt position ∧ b.readyAt position

def NandFormula.emit (gates : List NandGate) : NandFormula → List NandGate × Wire
  | .wire w => (gates, w)
  | .invert a =>
    let (before, source) := a.emit gates
    (before ++ [.invert source], .gate before.length)
  | .nand a b =>
    let (first, left) := a.emit gates
    let (before, right) := b.emit first
    (before ++ [.nand left right], .gate before.length)

theorem NandGate.evalGates_length (inputs values : Bits) (gates : List NandGate) :
    (evalGates inputs values gates).length = values.length + gates.length := by
  induction gates generalizing values with
  | nil => simp [evalGates]
  | cons _ rest ih => simp only [evalGates, ih, List.length_append, List.length_cons, List.length_nil]; omega

theorem NandGate.evalGates_append (inputs values : Bits) (before after : List NandGate) :
    evalGates inputs values (before ++ after) = evalGates inputs (evalGates inputs values before) after := by
  induction before generalizing values with
  | nil => rfl
  | cons next rest ih => exact ih (values ++ [next.eval inputs values])

theorem NandGate.evalGates_prefix (inputs values : Bits) (gates : List NandGate) :
    ∃ added, evalGates inputs values gates = values ++ added := by
  induction gates generalizing values with
  | nil => exact ⟨[], by simp [evalGates]⟩
  | cons next rest ih =>
    obtain ⟨added, path⟩ := ih (values ++ [next.eval inputs values])
    exact ⟨next.eval inputs values :: added, by rw [evalGates, path, List.append_assoc]; rfl⟩

theorem Wire.readyAt_mono {wire : Wire} {a b : Nat} (ready : wire.readyAt a) (extend : a ≤ b) : wire.readyAt b := by
  cases wire with
  | input _ => trivial
  | gate _ => exact ready.trans_le extend

theorem NandFormula.readyAt_mono {formula : NandFormula} {a b : Nat} (ready : formula.readyAt a) (extend : a ≤ b) :
    formula.readyAt b := by
  induction formula with
  | wire _ => exact Wire.readyAt_mono ready extend
  | invert _ ih => exact ih ready
  | nand _ _ ihLeft ihRight => exact ⟨ihLeft ready.1, ihRight ready.2⟩

theorem Wire.read_extend (inputs : Bits) {before : List NandGate} (after : List NandGate)
    {wire : Wire} (ready : wire.readyAt before.length) :
    wire.read inputs (NandGate.evalGates inputs [] (before ++ after)) =
      wire.read inputs (NandGate.evalGates inputs [] before) := by
  cases wire with
  | input _ => rfl
  | gate i =>
    rw [NandGate.evalGates_append]
    obtain ⟨added, eq⟩ := NandGate.evalGates_prefix inputs (NandGate.evalGates inputs [] before) after
    rw [eq, Wire.read, Wire.read, List.getElem?_append_left]
    simpa [NandGate.evalGates_length, Wire.readyAt] using ready

theorem NandFormula.eval_extend (inputs : Bits) {before : List NandGate} (after : List NandGate)
    {formula : NandFormula} (ready : formula.readyAt before.length) :
    formula.eval (Wire.read inputs (NandGate.evalGates inputs [] (before ++ after))) =
      formula.eval (Wire.read inputs (NandGate.evalGates inputs [] before)) := by
  induction formula with
  | wire _ => exact Wire.read_extend inputs after ready
  | invert _ ih => exact congrArg Bool.not (ih ready)
  | nand a b ihA ihB => simp only [NandFormula.eval, ihA ready.1, ihB ready.2]

private theorem read_appended_gate (inputs : Bits) (before : List NandGate) (gate : NandGate) :
    (Wire.gate before.length).read inputs (NandGate.evalGates inputs [] (before ++ [gate])) =
      gate.eval inputs (NandGate.evalGates inputs [] before) := by
  rw [NandGate.evalGates_append]
  simp only [NandGate.evalGates, Wire.read, List.getElem?_append, NandGate.evalGates_length, List.length_nil, Nat.zero_add,
    Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

theorem NandFormula.emit_correct (inputs : Bits) (formula : NandFormula) (gates : List NandGate)
    (ready : formula.readyAt gates.length) :
    let emitted := formula.emit gates
    (∃ added, emitted.1 = gates ++ added) ∧ emitted.2.readyAt emitted.1.length ∧
      emitted.2.read inputs (NandGate.evalGates inputs [] emitted.1) =
        formula.eval (Wire.read inputs (NandGate.evalGates inputs [] gates)) := by
  induction formula generalizing gates with
  | wire w => exact ⟨⟨[], by simp [emit]⟩, ready, rfl⟩
  | invert a ih =>
    obtain ⟨⟨added, extension⟩, _, law⟩ := ih gates ready
    generalize output : a.emit gates = result at extension law ⊢
    obtain ⟨before, source⟩ := result
    dsimp only at extension law
    simp only [emit, output]
    refine ⟨⟨added ++ [.invert source], by rw [extension, List.append_assoc]⟩, ?_, ?_⟩
    · simp [Wire.readyAt]
    · rw [read_appended_gate, NandGate.eval, law]
      rfl
  | nand a b ihA ihB =>
    obtain ⟨⟨aAdded, aExtension⟩, aReady, aLaw⟩ := ihA gates ready.1
    have bReady : b.readyAt (a.emit gates).1.length :=
      readyAt_mono ready.2 (by rw [aExtension, List.length_append]; omega)
    obtain ⟨⟨bAdded, bExtension⟩, _, bLaw⟩ := ihB (a.emit gates).1 bReady
    generalize aOutput : a.emit gates = aResult at aExtension aReady aLaw bExtension bLaw ⊢
    obtain ⟨first, left⟩ := aResult
    dsimp only at aExtension aReady aLaw bExtension bLaw
    generalize bOutput : b.emit first = bResult at bExtension bLaw ⊢
    obtain ⟨before, right⟩ := bResult
    dsimp only at bExtension bLaw
    simp only [emit, aOutput, bOutput]
    refine ⟨⟨aAdded ++ bAdded ++ [.nand left right], ?_⟩, ?_, ?_⟩
    · simp only [bExtension, aExtension, List.append_assoc]
    · simp [Wire.readyAt]
    · rw [read_appended_gate, NandGate.eval, bLaw]
      have aUnchanged := Wire.read_extend inputs bAdded aReady
      rw [← bExtension] at aUnchanged
      have bUnchanged := NandFormula.eval_extend inputs aAdded ready.2
      rw [← aExtension] at bUnchanged
      rw [aUnchanged, aLaw, bUnchanged]
      rfl

/-- A Boolean netlist with only NOT and NAND gates. -/
structure NandNetlist where
  inputs : List Unit
  gates : List NandGate
  outputs : List Wire
  deriving Repr, DecidableEq, BinaryEncoding

def NandNetlist.eval (c : NandNetlist) (inputs : Bits) : Bits :=
  c.outputs.map (Wire.read inputs (NandGate.evalGates inputs [] c.gates))

private def NandFormula.rename (rename : Wire → Wire) : NandFormula → NandFormula
  | .wire w => .wire (rename w)
  | .invert a => .invert (a.rename rename)
  | .nand a b => .nand (a.rename rename) (b.rename rename)

private theorem NandFormula.rename_ready (f : NandFormula) (rename : Wire → Wire) {n : Nat}
    (ready : ∀ w, (rename w).readyAt n) : (f.rename rename).readyAt n := by
  induction f with
  | wire w => exact ready w
  | invert _ ih => exact ih
  | nand _ _ ihA ihB => exact ⟨ihA, ihB⟩

private theorem NandFormula.eval_rename (formula : NandFormula) (rename : Wire → Wire) (read : Wire → Bool) :
    (formula.rename rename).eval read = formula.eval (fun wire => read (rename wire)) := by
  induction formula with
  | wire _ => rfl
  | invert _ ih => simp only [NandFormula.rename, eval, ih]
  | nand _ _ ihA ihB => simp only [NandFormula.rename, eval, ihA, ihB]

private def falseWire : Wire := .gate 2

private def initialGates : List NandGate :=
  [.invert (.input 0), .nand (.input 0) (.gate 0), .invert (.gate 1)]

private theorem read_falseWire (inputs : Bits) :
    falseWire.read inputs (NandGate.evalGates inputs [] initialGates) = false := by
  have h := Bool.eq_false_or_eq_true (inputs[0]?.getD false)
  rcases h with h | h <;> simp [falseWire, initialGates, Wire.read, NandGate.evalGates, NandGate.eval, h]

private def sourceWire (refs : List Wire) : Wire → Wire
  | .input i => .input i
  | .gate i => refs[i]?.getD falseWire

private def emitGates (gates : List NandGate) (refs : List Wire) :
    List BooleanGate → List NandGate × List Wire
  | [] => (gates, refs)
  | gate :: rest =>
    let (newGates, wire) := ((expandGate gate).rename (sourceWire refs)).emit gates
    emitGates newGates (refs ++ [wire]) rest

def toNandNetlist (c : BooleanCircuit) : NandNetlist :=
  let (gates, refs) := emitGates initialGates [] c.gates
  ⟨c.inputs, gates, c.outputs.map (fun i => sourceWire refs (.gate i))⟩

private def Agrees (inputs : Bits) (gates : List NandGate) (refs : List Wire) (values : Bits) : Prop :=
  falseWire.readyAt gates.length ∧
  falseWire.read inputs (NandGate.evalGates inputs [] gates) = false ∧
  (∀ w ∈ refs, w.readyAt gates.length) ∧
  refs.map (Wire.read inputs (NandGate.evalGates inputs [] gates)) = values

private theorem sourceWire_ready {gates : List NandGate} {refs : List Wire}
    (zero : falseWire.readyAt gates.length) (ready : ∀ w ∈ refs, w.readyAt gates.length) (wire : Wire) :
    (sourceWire refs wire).readyAt gates.length := by
  cases wire with
  | input _ => trivial
  | gate i =>
    change (refs[i]?.getD falseWire).readyAt gates.length
    cases h : refs[i]? with
    | none => exact zero
    | some w => exact ready w (List.mem_of_getElem? h)

private theorem sourceWire_read {inputs values : Bits} {gates : List NandGate} {refs : List Wire}
    (agree : Agrees inputs gates refs values) (wire : Wire) :
    (sourceWire refs wire).read inputs (NandGate.evalGates inputs [] gates) = wire.read inputs values := by
  cases wire with
  | input _ => rfl
  | gate i =>
    simp only [sourceWire]
    rw [← agree.2.2.2]
    change _ = (refs.map (Wire.read inputs (NandGate.evalGates inputs [] gates)))[i]?.getD false
    rw [List.getElem?_map]
    cases h : refs[i]? with
    | none => simpa using agree.2.1
    | some _ => rfl

private theorem emitGates_agrees (inputs : Bits) (source : List BooleanGate)
    (gates : List NandGate) (refs : List Wire) (values : Bits) (agree : Agrees inputs gates refs values) :
    let compiled := emitGates gates refs source
    Agrees inputs compiled.1 compiled.2 (evalGates inputs values source) := by
  induction source generalizing gates refs values with
  | nil => exact agree
  | cons gate rest ih =>
    let f := (expandGate gate).rename (sourceWire refs)
    obtain ⟨⟨added, extension⟩, wireReady, law⟩ :=
      f.emit_correct inputs gates ((expandGate gate).rename_ready _ (sourceWire_ready agree.1 agree.2.2.1))
    generalize result : f.emit gates = emitted at extension wireReady law ⊢
    obtain ⟨newGates, wire⟩ := emitted
    dsimp only at extension wireReady law
    have gateLaw : wire.read inputs (NandGate.evalGates inputs [] newGates) = gate.eval inputs values := by
      rw [law]
      dsimp only [f]
      rw [NandFormula.eval_rename]
      have reads := funext (sourceWire_read agree)
      rw [reads, expandGate_correct]
    have moreGates : gates.length ≤ newGates.length := by rw [extension, List.length_append]; omega
    have unchanged (w : Wire) (ready : w.readyAt gates.length) :
        w.read inputs (NandGate.evalGates inputs [] newGates) =
          w.read inputs (NandGate.evalGates inputs [] gates) := by
      rw [extension, Wire.read_extend inputs added ready]
    change Agrees inputs (emitGates (f.emit gates).1 (refs ++ [(f.emit gates).2]) rest).1
      (emitGates (f.emit gates).1 (refs ++ [(f.emit gates).2]) rest).2
      (evalGates inputs (values ++ [gate.eval inputs values]) rest)
    rw [result]
    refine ih newGates (refs ++ [wire]) _ ⟨Wire.readyAt_mono agree.1 moreGates,
      (unchanged _ agree.1).trans agree.2.1, ?_, ?_⟩
    · intro w mem
      rcases List.mem_append.mp mem with old | new
      · exact Wire.readyAt_mono (agree.2.2.1 w old) moreGates
      · simpa using List.mem_singleton.mp new ▸ wireReady
    · simp only [List.map_append, List.map_cons, List.map_nil, gateLaw]
      congr 1
      rw [← agree.2.2.2]
      exact List.map_congr_left (fun w mem => unchanged w (agree.2.2.1 w mem))

theorem toNandNetlist_correct (c : BooleanCircuit) (inputs : Bits) :
    c.toNandNetlist.eval inputs = c.eval inputs := by
  have agree : Agrees inputs initialGates [] [] :=
    ⟨by simp [falseWire, initialGates, Wire.readyAt], read_falseWire inputs, by simp, rfl⟩
  have law := emitGates_agrees inputs c.gates initialGates [] [] agree
  simp only [toNandNetlist, NandNetlist.eval, eval, List.map_map]
  exact List.map_congr_left fun i _ => sourceWire_read law (.gate i)

theorem toNandNetlist_outputs_ready (c : BooleanCircuit) :
    ∀ wire ∈ c.toNandNetlist.outputs, wire.readyAt c.toNandNetlist.gates.length := by
  have agree : Agrees [] initialGates [] [] :=
    ⟨by simp [falseWire, initialGates, Wire.readyAt], read_falseWire [], by simp, rfl⟩
  have law := emitGates_agrees [] c.gates initialGates [] [] agree
  intro wire member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact sourceWire_ready law.1 law.2.2.1 (.gate i)

/-- Give each circuit output its own gate so consumers can attach a gadget to it. -/
def routeOutputs (gates : List NandGate) : List Wire → List NandGate × List Nat
  | [] => (gates, [])
  | port :: more =>
    let first := gates ++ [.invert port]
    let second := first ++ [.invert (.gate gates.length)]
    let (net, outputs) := routeOutputs second more
    (net, first.length :: outputs)

private theorem routeOutputs_correct (inputs : Bits) (gates : List NandGate) (ports : List Wire)
    (ready : ∀ w ∈ ports, w.readyAt gates.length) :
    let routed := routeOutputs gates ports
    (∃ added, routed.1 = gates ++ added) ∧
      (∀ i ∈ routed.2, i < routed.1.length) ∧
      routed.2.map (fun i => (Wire.gate i).read inputs (NandGate.evalGates inputs [] routed.1)) =
        ports.map (Wire.read inputs (NandGate.evalGates inputs [] gates)) := by
  induction ports generalizing gates with
  | nil => exact ⟨⟨[], by simp [routeOutputs]⟩, by simp [routeOutputs], rfl⟩
  | cons first rest ih =>
    let invertGate := NandGate.invert first
    let negated := gates ++ [invertGate]
    let copied := negated ++ [.invert (.gate gates.length)]
    let routing := routeOutputs copied rest
    have copiedLen : gates.length ≤ copied.length := by simp [copied, negated]
    have result := ih copied (fun w hw => Wire.readyAt_mono (ready w (List.mem_cons_of_mem _ hw)) copiedLen)
    obtain ⟨⟨extra, extension⟩, valid, eval⟩ := result
    change routing.1 = copied ++ extra at extension
    change ∀ i ∈ routing.2, i < routing.1.length at valid
    change routing.2.map _ = rest.map _ at eval
    change (∃ added, routing.1 = gates ++ added) ∧
      (∀ i ∈ (negated.length :: routing.2), i < routing.1.length) ∧ _
    refine ⟨⟨invertGate :: .invert (.gate gates.length) :: extra, ?_⟩, ?_, ?_⟩
    · simp [extension, copied, negated, List.append_assoc]
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | restMem
      · simp [extension, copied, negated]
      · exact valid i restMem
    · have copiedReady : (Wire.gate negated.length).readyAt copied.length := by simp [Wire.readyAt, copied]
      have written : (Wire.gate negated.length).read inputs (NandGate.evalGates inputs [] routing.1) =
          first.read inputs (NandGate.evalGates inputs [] gates) := by
        rw [extension, Wire.read_extend inputs extra copiedReady]
        dsimp only [copied]
        rw [read_appended_gate, NandGate.eval]
        dsimp only [negated, invertGate]
        rw [read_appended_gate, NandGate.eval, Bool.not_not]
      have old (w : Wire) (mem : w ∈ rest) : w.read inputs (NandGate.evalGates inputs [] copied) =
          w.read inputs (NandGate.evalGates inputs [] gates) := by
        have readyOld := ready w (List.mem_cons_of_mem _ mem)
        simp only [copied, negated, List.append_assoc]
        exact Wire.read_extend inputs _ readyOld
      change (negated.length :: routing.2).map
          (fun i => (Wire.gate i).read inputs (NandGate.evalGates inputs [] routing.1)) =
        (first :: rest).map (Wire.read inputs (NandGate.evalGates inputs [] gates))
      rw [List.map_cons, List.map_cons, written, eval]
      exact congrArg _ (List.map_congr_left old)

theorem routeOutputs_eval (inputs : Bits) (net : NandNetlist) (ready : ∀ wire ∈ net.outputs, wire.readyAt net.gates.length) :
    let routed := routeOutputs net.gates net.outputs
    (∀ i ∈ routed.2, i < routed.1.length) ∧
      routed.2.map (fun i => (Wire.gate i).read inputs (NandGate.evalGates inputs [] routed.1)) = net.eval inputs :=
  (routeOutputs_correct inputs net.gates net.outputs ready).2

def Wire.inScope (width position : Nat) : Wire → Prop
  | .input index => index < width
  | .gate index => index < position

theorem Wire.inScope_mono {width before after : Nat} {wire : Wire} (ordered : before ≤ after)
    (valid : wire.inScope width before) : wire.inScope width after := by
  cases wire with
  | input _ => exact valid
  | gate _ => exact valid.trans_le ordered

def NandGate.inScope (width position : Nat) : NandGate → Prop
  | .invert arg => arg.inScope width position
  | .nand left right => left.inScope width position ∧ right.inScope width position

def NandGate.topological (width : Nat) (gates : List NandGate) : Prop :=
  ∀ gate index, (gate, index) ∈ gates.zipIdx → gate.inScope width index

private theorem NandGate.extend_topological {width : Nat} {gates : List NandGate} {next : NandGate}
    (valid : topological width gates) (ready : next.inScope width gates.length) : topological width (gates ++ [next]) := by
  intro gate index member
  simp only [List.zipIdx_append, List.mem_append, Nat.zero_add, List.zipIdx_singleton, List.mem_singleton,
    Prod.mk.injEq] at member
  rcases member with original | ⟨rfl, rfl⟩
  · exact valid gate index original
  · exact ready

private def NandFormula.scoped (allows : Wire → Prop) : NandFormula → Prop
  | .wire w => allows w
  | .invert a => a.scoped allows
  | .nand a b => a.scoped allows ∧ b.scoped allows

private theorem NandFormula.scoped_mono {p q : Wire → Prop} (f : NandFormula) (imp : ∀ w, p w → q w)
    (fits : f.scoped p) : f.scoped q := by
  induction f with
  | wire w => exact imp w fits
  | invert a ih => exact ih fits
  | nand a b ihA ihB => exact ⟨ihA fits.1, ihB fits.2⟩

private theorem NandFormula.emit_topological {width : Nat} (f : NandFormula) (gates : List NandGate)
    (ready : f.scoped (Wire.inScope width gates.length)) (valid : NandGate.topological width gates) :
    let emitted := f.emit gates
    (∃ appended, emitted.1 = gates ++ appended) ∧ NandGate.topological width emitted.1 ∧
      emitted.2.inScope width emitted.1.length := by
  induction f generalizing gates with
  | wire w => exact ⟨⟨[], by simp [emit]⟩, valid, ready⟩
  | invert a ih =>
    obtain ⟨⟨added, extension⟩, ok, source⟩ := ih gates ready valid
    let out := a.emit gates
    change out.1 = gates ++ added at extension
    change (∃ appended, out.1 ++ [.invert out.2] = gates ++ appended) ∧
      NandGate.topological width (out.1 ++ [.invert out.2]) ∧
      (Wire.gate out.1.length).inScope width (out.1 ++ [NandGate.invert out.2]).length
    refine ⟨⟨added ++ [NandGate.invert out.2], by simp only [extension, List.append_assoc]⟩,
      NandGate.extend_topological ok source, by simp [Wire.inScope]⟩
  | nand a b ihA ihB =>
    let first := a.emit gates
    obtain ⟨⟨addedA, extensionA⟩, okA, left⟩ := ihA gates ready.1 valid
    have firstLength : gates.length ≤ first.1.length := by rw [show first.1 = gates ++ addedA from extensionA]; simp
    let second := b.emit first.1
    obtain ⟨⟨addedB, extensionB⟩, okB, right⟩ :=
      ihB first.1 (b.scoped_mono (fun _ => Wire.inScope_mono firstLength) ready.2) okA
    have more : first.1.length ≤ second.1.length := by rw [show second.1 = first.1 ++ addedB from extensionB]; simp
    let new := NandGate.nand first.2 second.2
    change (∃ appended, second.1 ++ [new] = gates ++ appended) ∧
      NandGate.topological width (second.1 ++ [new]) ∧ (Wire.gate second.1.length).inScope width (second.1 ++ [new]).length
    refine ⟨⟨addedA ++ addedB ++ [new], ?_⟩,
      NandGate.extend_topological okB ⟨Wire.inScope_mono more left, right⟩, by simp [Wire.inScope]⟩
    rw [show second.1 = first.1 ++ addedB from extensionB, show first.1 = gates ++ addedA from extensionA]
    simp only [List.append_assoc]

private theorem expandGate_scoped (gate : BooleanGate) {width : Nat} (positive : 0 < width) {position : Nat}
    (valid : gate.ready width position = true) :
    (expandGate gate).scoped (fun | .input i => i < width | .gate _ => True) := by
  cases gate with
  | input i =>
    change i < width
    exact of_decide_eq_true valid
  | const bit => cases bit <;> simp [expandGate, NandFormula.trueValue, NandFormula.scoped, positive]
  | not i => trivial
  | and i j | or i j => exact ⟨trivial, trivial⟩
  | select c a b => exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  | equal left right =>
    have trueFits : NandFormula.trueValue.scoped (fun | .input i => i < width | .gate _ => True) := ⟨positive, positive⟩
    simp only [expandGate, NandFormula.sameWires]
    split
    · induction left.zip right with
      | nil => exact trueFits
      | cons pair tail ih => exact ⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ih⟩
    · exact trueFits

private theorem NandFormula.rename_scoped (f : NandFormula) (rename : Wire → Wire) (p : Wire → Prop) :
    (f.rename rename).scoped p ↔ f.scoped (fun w => p (rename w)) := by
  induction f with
  | wire _ => rfl
  | invert a ih => exact ih
  | nand a b ihA ihB => exact and_congr ihA ihB

private theorem sourceWire_inScope {width position : Nat} {refs : List Wire}
    (zero : falseWire.inScope width position) (known : ∀ w ∈ refs, w.inScope width position) (w : Wire)
    (provided : (match w with | .input i => i < width | .gate _ => True)) :
    (sourceWire refs w).inScope width position := by
  cases w with
  | input i => exact provided
  | gate i =>
    change (refs[i]?.getD falseWire).inScope width position
    cases h : refs[i]? with
    | none => exact zero
    | some w => exact known w (List.mem_of_getElem? h)

private theorem emitGates_topological {width : Nat} (positive : 0 < width) (source : List BooleanGate)
    (position : Nat) (gates : List NandGate) (refs : List Wire) (validSource : validGates width position source = true)
    (topological : NandGate.topological width gates) (zero : falseWire.inScope width gates.length)
    (known : ∀ w ∈ refs, w.inScope width gates.length) :
    let net := emitGates gates refs source
    NandGate.topological width net.1 ∧ falseWire.inScope width net.1.length ∧
      (∀ w ∈ net.2, w.inScope width net.1.length) := by
  induction source generalizing gates refs position with
  | nil => exact ⟨topological, zero, known⟩
  | cons gate rest ih =>
    have ⟨current, later⟩ := Bool.and_eq_true_iff.mp validSource
    let formula := (expandGate gate).rename (sourceWire refs)
    have scope : formula.scoped (Wire.inScope width gates.length) :=
      (NandFormula.rename_scoped _ _ _).mpr ((expandGate gate).scoped_mono (sourceWire_inScope zero known)
        (expandGate_scoped gate positive current))
    obtain ⟨⟨added, extension⟩, valid, port⟩ := formula.emit_topological gates scope topological
    let extra := formula.emit gates
    have larger : gates.length ≤ extra.1.length := by rw [show extra.1 = gates ++ added from extension]; simp
    have available : ∀ w ∈ refs ++ [extra.2], w.inScope width extra.1.length := by
      intro w member
      rcases List.mem_append.mp member with seen | added
      · exact Wire.inScope_mono larger (known w seen)
      · exact (List.mem_singleton.mp added).symm ▸ port
    exact ih (position + 1) extra.1 (refs ++ [extra.2]) later valid (Wire.inScope_mono larger zero) available

theorem toNandNetlist_topological (c : BooleanCircuit) (positive : 0 < c.inputWidth) (valid : c.valid = true) :
    NandGate.topological c.inputWidth c.toNandNetlist.gates ∧
      (∀ wire ∈ c.toNandNetlist.outputs, wire.inScope c.inputWidth c.toNandNetlist.gates.length) := by
  have sourceValid := (Bool.and_eq_true_iff.mp valid).1
  have start : NandGate.topological c.inputWidth initialGates := by
    intro gate index member
    simp [initialGates] at member
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [NandGate.inScope, Wire.inScope, positive]
  have ⟨scope, zero, refs⟩ := emitGates_topological positive c.gates 0 initialGates [] sourceValid start
    (by simp [falseWire, initialGates, Wire.inScope]) (by simp)
  refine ⟨scope, ?_⟩
  intro wire member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  exact sourceWire_inScope zero refs (.gate i) trivial

theorem routeOutputs_topological {width : Nat} (gates : List NandGate) (ports : List Wire)
    (valid : NandGate.topological width gates) (ready : ∀ w ∈ ports, w.inScope width gates.length) :
    NandGate.topological width (routeOutputs gates ports).1 := by
  induction ports generalizing gates with
  | nil => exact valid
  | cons port rest ih =>
    let negated := gates ++ [NandGate.invert port]
    let copied := negated ++ [NandGate.invert (.gate gates.length)]
    have negatedValid : NandGate.topological width negated :=
      NandGate.extend_topological valid (ready port List.mem_cons_self)
    have copyReady : (Wire.gate gates.length).inScope width negated.length := by
      simp [Wire.inScope, negated]
    have copiedValid : NandGate.topological width copied := NandGate.extend_topological negatedValid copyReady
    have larger : gates.length ≤ copied.length := by simp [copied, negated]
    exact ih copied copiedValid (fun w member => Wire.inScope_mono larger (ready w (List.mem_cons_of_mem _ member)))

@[simp] theorem routeOutputs_count (gates : List NandGate) (ports : List Wire) :
    (routeOutputs gates ports).2.length = ports.length := by
  induction ports generalizing gates with
  | nil => rfl
  | cons port rest ih => simp [routeOutputs, ih]

private def routeBlock (base : Nat) (port : Wire × Nat) : List NandGate :=
  [.invert port.1, .invert (.gate (base + 2 * port.2))]

/-- Assign disjoint two-gate blocks to the outputs. -/
def routeOutputBlocks (gates : List NandGate) (ports : List Wire) : List NandGate × List Nat :=
  let numbered := ports.zipIdx
  let base := gates.length
  (gates ++ numbered.flatMap (routeBlock base), numbered.map (fun port => base + 2 * port.2 + 1))

theorem routeOutputBlocks_eq (gates : List NandGate) (ports : List Wire) :
    routeOutputBlocks gates ports = routeOutputs gates ports := by
  induction ports generalizing gates with
  | nil => simp [routeOutputBlocks, routeOutputs]
  | cons port rest ih =>
    let before := gates ++ [NandGate.invert port]
    let after := before ++ [NandGate.invert (.gate gates.length)]
    have beforeLength : before.length = gates.length + 1 := by simp [before]
    have afterLength : after.length = gates.length + 2 := by simp [after, before]
    change _ = ((routeOutputs after rest).1, before.length :: (routeOutputs after rest).2)
    rw [← ih after]
    have counters : rest.zipIdx 1 = rest.zipIdx.map (fun p => (p.1, p.2 + 1)) := by
      rw [List.zipIdx_succ]
    simp only [routeOutputBlocks, List.zipIdx_cons, counters, List.flatMap_cons, List.map_cons, List.map_map,
      List.flatMap_map, Function.comp_def, afterLength, beforeLength, routeBlock, Nat.mul_zero, Nat.add_zero]
    congr 1
    · rw [show after = gates ++ [NandGate.invert port, NandGate.invert (.gate gates.length)] by simp [after, before, List.append_assoc],
        List.append_assoc]
      congr 1
      apply congrArg (fun rest => [NandGate.invert port, NandGate.invert (.gate gates.length)] ++ rest)
      apply List.flatMap_congr
      intro p _
      have eq : gates.length + 2 * (p.2 + 1) = gates.length + 2 + 2 * p.2 := by omega
      simp only [routeBlock, eq]
    · congr 1
      exact List.map_congr_left (fun p _ => by rw [Nat.mul_add, Nat.mul_one]; omega)

private def emitNot (gates : List NandGate) (wire : Wire) : List NandGate × Wire :=
  (gates ++ [.invert wire], .gate gates.length)

private def emitNand (gates : List NandGate) (a b : Wire) : List NandGate × Wire :=
  (gates ++ [.nand a b], .gate gates.length)

private def emitAnd (gates : List NandGate) (a b : Wire) : List NandGate × Wire :=
  let (withNand, result) := emitNand gates a b
  emitNot withNand result

private def emitTrue (gates : List NandGate) : List NandGate × Wire :=
  let (withNegation, negated) := emitNot gates (.input 0)
  emitNand withNegation (.input 0) negated

private def emitSame (gates : List NandGate) (a b : Wire) : List NandGate × Wire :=
  let (withBoth, both) := emitAnd gates a b
  let (withNotBoth, notBoth) := emitNot withBoth both
  let (withNotA, notA) := emitNot withNotBoth a
  let (withNotB, notB) := emitNot withNotA b
  let (withNeither, neither) := emitAnd withNotB notA notB
  let (withNotNeither, notNeither) := emitNot withNeither neither
  emitNand withNotNeither notBoth notNeither

private def emitEqual (refs : List Wire) (gates : List NandGate) : List (Nat × Nat) → List NandGate × Wire
  | [] => emitTrue gates
  | (a, b) :: rest =>
    let (withHead, head) := emitSame gates (sourceWire refs (.gate a)) (sourceWire refs (.gate b))
    let (withTail, tail) := emitEqual refs withHead rest
    emitAnd withTail head tail

private def equalityBlock (start : Nat) (a b : Wire) : List NandGate :=
  [.nand a b, .invert (.gate start), .invert (.gate (start + 1)),
    .invert a, .invert b, .nand (.gate (start + 3)) (.gate (start + 4)),
    .invert (.gate (start + 5)), .invert (.gate (start + 6)),
    .nand (.gate (start + 2)) (.gate (start + 7))]

private theorem emitSame_block (gates : List NandGate) (a b : Wire) :
    emitSame gates a b = (gates ++ equalityBlock gates.length a b, .gate (gates.length + 8)) := by
  simp [emitSame, emitAnd, emitNot, emitNand, equalityBlock, List.append_assoc]

private def equalityHeads (refs : List Wire) (start : Nat) (ports : List (Nat × Nat)) : List NandGate :=
  ports.zipIdx.flatMap fun (pair, index) =>
    equalityBlock (start + 9 * index) (sourceWire refs (.gate pair.1)) (sourceWire refs (.gate pair.2))

private def equalityConjunctions (start width : Nat) : List NandGate :=
  (List.range width).flatMap fun index =>
    let prefixLength := start + 9 * width + 2 * index
    let matchGate := start + 9 * (width - 1 - index) + 8
    [.nand (.gate matchGate) (.gate (prefixLength + 1)), .invert (.gate (prefixLength + 2))]

private def emitEqualBlocks (refs : List Wire) (gates : List NandGate) (ports : List (Nat × Nat)) : List NandGate × Wire :=
  let start := gates.length
  let middle := start + 9 * ports.length
  let head := equalityHeads refs start ports
  let truth := [NandGate.invert (.input 0), .nand (.input 0) (.gate middle)]
  (gates ++ head ++ truth ++ equalityConjunctions start ports.length, .gate (start + 11 * ports.length + 1))

private theorem equalityHeads_count (refs : List Wire) (start : Nat) (ports : List (Nat × Nat)) :
    (equalityHeads refs start ports).length = 9 * ports.length := by
  simp [equalityHeads, equalityBlock, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem equalityConjunctions_count (start width : Nat) :
    (equalityConjunctions start width).length = 2 * width := by
  simp [equalityConjunctions, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_comm]

private theorem equalityHeads_cons (refs : List Wire) (start : Nat) (p : Nat × Nat) (ps : List (Nat × Nat)) :
    equalityHeads refs start (p :: ps) =
      equalityBlock start (sourceWire refs (.gate p.1)) (sourceWire refs (.gate p.2)) ++ equalityHeads refs (start + 9) ps := by
  simp only [equalityHeads, List.zipIdx_cons, List.flatMap_cons, Nat.mul_zero, Nat.add_zero]
  congr 1
  rw [List.zipIdx_succ, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨pair, idx⟩ _
  change equalityBlock (start + 9 * (idx + 1)) _ _ = equalityBlock (start + 9 + 9 * idx) _ _
  rw [show start + 9 * (idx + 1) = start + 9 + 9 * idx by omega]

private theorem equalityConjunctions_succ (start width : Nat) :
    equalityConjunctions start (width + 1) = equalityConjunctions (start + 9) width ++
      [.nand (.gate (start + 8)) (.gate (start + 9 + 11 * width + 1)),
        .invert (.gate (start + 9 + 11 * width + 2))] := by
  unfold equalityConjunctions
  rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1
  · apply List.flatMap_congr
    intro i member
    have h := List.mem_range.mp member
    have matchIndex : start + 9 * (width + 1 - 1 - i) + 8 = start + 9 + 9 * (width - 1 - i) + 8 := by omega
    have flags : start + 9 * (width + 1) + 2 * i = start + 9 + 9 * width + 2 * i := by omega
    simp only [matchIndex, flags]
  · simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, Nat.add_zero]
    have flags : start + 9 * (width + 1) + 2 * width = start + 9 + 11 * width := by omega
    rw [flags]

private theorem emitEqualBlocks_eq (refs : List Wire) (gates : List NandGate) (ports : List (Nat × Nat)) :
    emitEqualBlocks refs gates ports = emitEqual refs gates ports := by
  induction ports generalizing gates with
  | nil => simp [emitEqualBlocks, emitEqual, equalityHeads, equalityConjunctions, emitTrue, emitNot, emitNand, List.append_assoc]
  | cons p ps ih =>
    let first := equalityBlock gates.length (sourceWire refs (.gate p.1)) (sourceWire refs (.gate p.2))
    let head := gates ++ first
    let tail := emitEqualBlocks refs head ps
    have headCount : head.length = gates.length + 9 := by simp [head, first, equalityBlock]
    have tailCount : tail.1.length = head.length + 11 * ps.length + 2 := by
      simp only [tail, emitEqualBlocks, List.length_append, equalityHeads_count, equalityConjunctions_count,
        List.length_cons, List.length_nil]
      omega
    change emitEqualBlocks refs gates (p :: ps) =
      (let (gs, wire) := emitSame gates (sourceWire refs (.gate p.1)) (sourceWire refs (.gate p.2))
       let (ts, tip) := emitEqual refs gs ps
       emitAnd ts wire tip)
    rw [emitSame_block]
    change emitEqualBlocks refs gates (p :: ps) = emitAnd (emitEqual refs head ps).1 (.gate (gates.length + 8)) (emitEqual refs head ps).2
    rw [← ih head]
    change emitEqualBlocks refs gates (p :: ps) = emitAnd tail.1 (.gate (gates.length + 8)) tail.2
    simp only [emitAnd, emitNand, emitNot, List.length_append, List.length_cons, List.length_nil]
    change emitEqualBlocks refs gates (p :: ps) =
      (tail.1 ++ [.nand (.gate (gates.length + 8)) tail.2] ++ [.invert (.gate tail.1.length)], .gate (tail.1.length + 1))
    rw [tailCount, headCount]
    dsimp only [tail, emitEqualBlocks]
    simp only [equalityHeads_cons, List.length_cons, equalityConjunctions_succ, headCount, ← List.append_assoc]
    rw [show gates.length + 9 * (ps.length + 1) = gates.length + 9 + 9 * ps.length by omega,
      show gates.length + 11 * (ps.length + 1) + 1 = gates.length + 9 + 11 * ps.length + 2 + 1 by omega]
    simp [head, first, List.append_assoc]

private def emitGate (refs : List Wire) (gates : List NandGate) : BooleanGate → List NandGate × Wire
  | .input i => (gates, .input i)
  | .const true => emitTrue gates
  | .const false => let (next, wire) := emitTrue gates; emitNot next wire
  | .not i => emitNot gates (sourceWire refs (.gate i))
  | .and i j => emitAnd gates (sourceWire refs (.gate i)) (sourceWire refs (.gate j))
  | .or i j =>
    let (withLeft, left) := emitNot gates (sourceWire refs (.gate i))
    let (withRight, right) := emitNot withLeft (sourceWire refs (.gate j))
    emitNand withRight left right
  | .select c a b =>
    let control := sourceWire refs (.gate c)
    let (withHigh, high) := emitAnd gates control (sourceWire refs (.gate a))
    let (withNotHigh, notHigh) := emitNot withHigh high
    let (withNotControl, notControl) := emitNot withNotHigh control
    let (withLow, low) := emitAnd withNotControl notControl (sourceWire refs (.gate b))
    let (withNotLow, notLow) := emitNot withLow low
    emitNand withNotLow notHigh notLow
  | .equal left right =>
    if left.length == right.length then emitEqualBlocks refs gates (left.zip right)
    else let (next, wire) := emitTrue gates; emitNot next wire

private theorem emitEqual_eq (refs : List Wire) (gates : List NandGate) (ports : List (Nat × Nat)) :
    emitEqual refs gates ports =
      ((ports.foldr (fun (a, b) tail => (NandFormula.sameBit a b).conj tail) NandFormula.trueValue).rename
        (sourceWire refs)).emit gates := by
  induction ports generalizing gates with
  | nil => rfl
  | cons port rest ih =>
    obtain ⟨a, b⟩ := port
    simp only [emitEqual]
    rw [ih]
    rfl

private theorem emitGate_eq (refs : List Wire) (gates : List NandGate) (gate : BooleanGate) :
    emitGate refs gates gate = ((expandGate gate).rename (sourceWire refs)).emit gates := by
  cases gate with
  | input _ | not _ | and _ _ | or _ _ | select _ _ _ => rfl
  | const b => cases b <;> rfl
  | equal left right =>
    simp only [emitGate, expandGate, NandFormula.sameWires]
    split
    · exact (emitEqualBlocks_eq refs gates (left.zip right)).trans (emitEqual_eq refs gates (left.zip right))
    · rfl

private def gateBlockLength : BooleanGate → Nat
  | .input _ => 0
  | .const true | .and .. => 2
  | .const false | .or .. => 3
  | .not _ => 1
  | .select .. => 8
  | .equal left right => if left.length == right.length then 11 * left.length + 2 else 3

private def gateBlockOutput (start : Nat) : BooleanGate → Wire
  | .input i => .input i
  | gate => .gate (start + (gateBlockLength gate - 1))

private def emitGateBlock (start : Nat) (refs : List Wire) : BooleanGate → List NandGate
  | .input _ => []
  | .const true => [.invert (.input 0), .nand (.input 0) (.gate start)]
  | .const false => [.invert (.input 0), .nand (.input 0) (.gate start), .invert (.gate (start + 1))]
  | .not i => [.invert (sourceWire refs (.gate i))]
  | .and i j => [.nand (sourceWire refs (.gate i)) (sourceWire refs (.gate j)), .invert (.gate start)]
  | .or i j => [.invert (sourceWire refs (.gate i)), .invert (sourceWire refs (.gate j)),
      .nand (.gate start) (.gate (start + 1))]
  | .select c a b =>
    let control := sourceWire refs (.gate c)
    [.nand control (sourceWire refs (.gate a)), .invert (.gate start), .invert (.gate (start + 1)),
      .invert control, .nand (.gate (start + 3)) (sourceWire refs (.gate b)),
      .invert (.gate (start + 4)), .invert (.gate (start + 5)), .nand (.gate (start + 2)) (.gate (start + 6))]
  | .equal left right =>
    if left.length == right.length then
      equalityHeads refs start (left.zip right) ++
        [.invert (.input 0), .nand (.input 0) (.gate (start + 9 * left.length))] ++
        equalityConjunctions start left.length
    else [.invert (.input 0), .nand (.input 0) (.gate start), .invert (.gate (start + 1))]

private theorem emitGateBlock_count (start : Nat) (refs : List Wire) (gate : BooleanGate) :
    (emitGateBlock start refs gate).length = gateBlockLength gate := by
  cases gate with
  | input _ | not _ | and _ _ | or _ _ | select _ _ _ => rfl
  | const b => cases b <;> rfl
  | equal left right =>
    simp only [emitGateBlock, gateBlockLength]
    split
    · rename_i lengths
      simp only [List.length_append, equalityHeads_count, equalityConjunctions_count, List.length_zip,
        min_eq_left (beq_iff_eq.mp lengths).le, List.length_cons, List.length_nil]
      omega
    · rfl

private theorem emitGateBlock_eq (gates : List NandGate) (refs : List Wire) (gate : BooleanGate) :
    emitGate refs gates gate = (gates ++ emitGateBlock gates.length refs gate, gateBlockOutput gates.length gate) := by
  cases gate with
  | input i => simp [emitGate, emitGateBlock, gateBlockOutput]
  | not i => simp [emitGate, emitGateBlock, gateBlockOutput, gateBlockLength, emitNot]
  | and i j => simp [emitGate, emitGateBlock, gateBlockOutput, gateBlockLength, emitAnd, emitNand, emitNot, List.append_assoc]
  | or i j => simp [emitGate, emitGateBlock, gateBlockOutput, gateBlockLength, emitNot, emitNand, List.append_assoc]
  | select c a b =>
    simp [emitGate, emitGateBlock, gateBlockOutput, gateBlockLength, emitAnd, emitNot, emitNand, List.append_assoc]
  | const b =>
    cases b <;> simp [emitGate, emitGateBlock, gateBlockOutput, gateBlockLength, emitTrue, emitNot, emitNand, List.append_assoc]
  | equal left right =>
    change (_ : List NandGate × Wire) = (gates ++ _, .gate (gates.length + (gateBlockLength (.equal left right) - 1)))
    simp only [emitGate, emitGateBlock, gateBlockLength]
    split
    · rename_i lengths
      simp only [emitEqualBlocks, List.length_zip, min_eq_left (beq_iff_eq.mp lengths).le, List.append_assoc]
      congr 1
    · simp [emitTrue, emitNot, emitNand, List.append_assoc]

private def locateGateBlocks (start : Nat) : List BooleanGate → List (Nat × BooleanGate)
  | [] => []
  | gate :: tail => (start, gate) :: locateGateBlocks (start + gateBlockLength gate) tail

private def blockWire (located : Nat × BooleanGate) : Wire := gateBlockOutput located.1 located.2

private def emitLocatedBlocks (refs : List Wire) (located : List (Nat × BooleanGate)) (startIndex : Nat) : List NandGate :=
  (located.zipIdx startIndex).flatMap fun ((start, gate), index) => emitGateBlock start (refs.take index) gate

private theorem emitLocatedBlocks_eq (gates : List NandGate) (refs : List Wire) (source : List BooleanGate) :
    let located := locateGateBlocks gates.length source
    let wires := refs ++ located.map blockWire
    emitGates gates refs source = (gates ++ emitLocatedBlocks wires located refs.length, wires) := by
  induction source generalizing gates refs with
  | nil => simp [locateGateBlocks, emitLocatedBlocks, emitGates]
  | cons gate rest ih =>
    let emitted := emitGateBlock gates.length refs gate
    let added := gates ++ emitted
    let wire := gateBlockOutput gates.length gate
    let prefixRefs := refs ++ [wire]
    have count : added.length = gates.length + gateBlockLength gate := by
      simp only [added, emitted, List.length_append, emitGateBlock_count]
    have prefixCount : prefixRefs.length = refs.length + 1 := by simp [prefixRefs]
    have extend (tail : List Wire) : (refs ++ wire :: tail).take refs.length = refs := List.take_left
    simp only [emitGates, ← emitGate_eq, emitGateBlock_eq]
    change emitGates added prefixRefs rest = _
    rw [ih]
    simp only [emitLocatedBlocks, locateGateBlocks, List.map_cons, blockWire, List.zipIdx_cons, List.flatMap_cons,
      count, prefixCount]
    rw [extend]
    simp only [added, emitted, prefixRefs, wire, List.append_assoc, List.singleton_append]

/-- Locate each gate block before emitting it, so the emitter never copies a growing netlist. -/
def assembleNandNetlist (c : BooleanCircuit) : NandNetlist :=
  let located := locateGateBlocks initialGates.length c.gates
  let refs := located.map blockWire
  let gates := initialGates ++ emitLocatedBlocks refs located 0
  ⟨c.inputs, gates, c.outputs.map (fun i => sourceWire refs (.gate i))⟩

theorem assembleNandNetlist_eq (c : BooleanCircuit) : c.assembleNandNetlist = c.toNandNetlist := by
  simp only [assembleNandNetlist, toNandNetlist, emitLocatedBlocks_eq, List.nil_append, List.length_nil]

end TFNP.BooleanCircuit
