import TFNP.Data.Circuit.Wiring
import TFNP.Reductions.EndOfPotentialLineToLocalOpt.Correctness

/-! # Building the next-state and cost circuits -/

namespace TFNP.EndOfPotentialLineToLocalOpt

open BooleanCircuit

private def inputStage (x : EndOfPotentialLine.Instance) : BooleanCircuit :=
  identityFor x.line.successor.inputs

private def vertexPins (x : EndOfPotentialLine.Instance) : List Nat := (inputStage x).outputs

private def successorStage (x : EndOfPotentialLine.Instance) : BooleanCircuit :=
  (inputStage x).plug x.line.successor

private def predecessorStage (x : EndOfPotentialLine.Instance) : BooleanCircuit :=
  ((successorStage x).withOutputs (vertexPins x)).plug x.line.predecessor

private def potentialStage (x : EndOfPotentialLine.Instance) : BooleanCircuit :=
  ((predecessorStage x).withOutputs (vertexPins x)).plug x.potential

private def onSuccessor (x : EndOfPotentialLine.Instance) : BooleanCircuit :=
  (potentialStage x).emit (.equal (successorStage x).outputs (vertexPins x))

private def onPredecessor (x : EndOfPotentialLine.Instance) : BooleanCircuit :=
  (onSuccessor x).emit (.equal (predecessorStage x).outputs (vertexPins x))

private def isolatedStage (x : EndOfPotentialLine.Instance) : BooleanCircuit :=
  let pos := (potentialStage x).gates.length
  (onPredecessor x).emit (.and pos (pos + 1))

def build (x : EndOfPotentialLine.Instance) : LocalOpt.Instance :=
  let extension := isolatedStage x
  let isolatedWire := (onPredecessor x).gates.length
  let zeroWire := extension.gates.length
  let hasZero := extension.emit (.const false)
  let zeroPins := (vertexPins x).map (fun _ => zeroWire)
  let next := hasZero.emitSelectors isolatedWire zeroPins (successorStage x).outputs
  let comp := extension.emitNots (potentialStage x).outputs
  ⟨next, comp.withOutputs (isolatedWire :: comp.outputs)⟩

private theorem stageWidths (x : EndOfPotentialLine.Instance) (valid : x.valid = true) :
    x.line.successor.valid = true ∧
    x.line.predecessor.valid = true ∧
    x.line.successor.outputWidth = x.line.successor.inputWidth ∧
    x.line.successor.inputWidth = x.line.predecessor.inputWidth ∧
    x.potential.valid = true ∧ x.line.successor.inputWidth = x.potential.inputWidth := by
  have line := x.valid_line valid
  simp only [EndOfLine.Instance.valid, validSelfMap, Bool.and_eq_true, beq_iff_eq] at line
  simp only [EndOfPotentialLine.Instance.valid, Bool.and_eq_true, beq_iff_eq] at valid
  exact ⟨line.1.1.1.1.1, line.1.1.1.2.1, line.1.1.1.1.2.symm, line.1.1.2,
    valid.1.1.2, valid.1.2.symm⟩

private theorem vertexLength (x : EndOfPotentialLine.Instance) :
    (vertexPins x).length = x.line.successor.inputWidth := by
  simp [vertexPins, inputStage, identityFor, inputWidth]

private theorem successorLength (x : EndOfPotentialLine.Instance) (valid : x.valid = true) :
    (successorStage x).outputs.length = x.line.successor.inputWidth := by
  simpa [successorStage, plug, outputWidth] using (stageWidths x valid).2.2.1

private theorem inputStage_le (x : EndOfPotentialLine.Instance) :
    (inputStage x).gates.length ≤ (successorStage x).gates.length := by
  simp [successorStage, plug]

private theorem successorStage_le (x : EndOfPotentialLine.Instance) :
    (successorStage x).gates.length ≤ (predecessorStage x).gates.length := by
  simp [predecessorStage, plug, withOutputs]

private theorem predecessorStage_le (x : EndOfPotentialLine.Instance) :
    (predecessorStage x).gates.length ≤ (potentialStage x).gates.length := by
  simp [potentialStage, plug, withOutputs]

private theorem isolatedStage_length (x : EndOfPotentialLine.Instance) :
    (isolatedStage x).gates.length = (potentialStage x).gates.length + 3 := by
  simp [isolatedStage, onPredecessor, onSuccessor, emit]

private theorem vertexBound (x : EndOfPotentialLine.Instance) (j : Nat) (hj : j ∈ vertexPins x) :
    j < (inputStage x).gates.length := pins_bounded _ (identityFor_valid _) j hj

private theorem stageValidity (x : EndOfPotentialLine.Instance) (valid : x.valid = true) :
    (successorStage x).valid = true ∧ (predecessorStage x).valid = true ∧
      (potentialStage x).valid = true := by
  obtain ⟨sv, pv, _, pw, gv, gw⟩ := stageWidths x valid
  have s : (successorStage x).valid = true :=
    valid_plug _ _ (identityFor_valid _) sv (vertexLength x)
  have predInput := withOutputs_valid (successorStage x) (vertexPins x) s
    (fun j hj => (vertexBound x j hj).trans_le (inputStage_le x))
  have p : (predecessorStage x).valid = true :=
    valid_plug _ _ predInput pv ((vertexLength x).trans pw)
  have potInput := withOutputs_valid (predecessorStage x) (vertexPins x) p
    (fun j hj => (vertexBound x j hj).trans_le ((inputStage_le x).trans (successorStage_le x)))
  exact ⟨s, p, valid_plug _ _ potInput gv ((vertexLength x).trans gw)⟩

private theorem isolatedStage_valid (x : EndOfPotentialLine.Instance) (valid : x.valid = true) :
    (isolatedStage x).valid = true := by
  obtain ⟨vs, vp, vg⟩ := stageValidity x valid
  have vertexInPotential (j : Nat) (h : j ∈ vertexPins x) : j < (potentialStage x).gates.length :=
    (vertexBound x j h).trans_le (((inputStage_le x).trans (successorStage_le x)).trans (predecessorStage_le x))
  have first : (onSuccessor x).valid = true := by
    apply emit_valid _ _ vg
    simp only [BooleanGate.ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun j h => (pins_bounded _ vs j h).trans_le
      ((successorStage_le x).trans (predecessorStage_le x)), vertexInPotential⟩
  have second : (onPredecessor x).valid = true := by
    apply emit_valid _ _ first
    simp only [BooleanGate.ready, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, onSuccessor,
      emit, List.length_append, List.length_cons, List.length_nil]
    exact ⟨fun j h => (pins_bounded _ vp j h).trans_le ((predecessorStage_le x).trans (Nat.le_succ _)),
      fun j h => (vertexInPotential j h).trans_le (Nat.le_succ _)⟩
  apply emit_valid _ _ second
  simp [BooleanGate.ready, onPredecessor, onSuccessor, emit]

private theorem stageReads (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (v : Bits) (len : v.length = x.line.successor.inputWidth) :
    let values := (potentialStage x).wires v
    (vertexPins x).map (readWire values) = v ∧
    (successorStage x).outputs.map (readWire values) = x.line.successor.eval v ∧
    (predecessorStage x).outputs.map (readWire values) = x.line.predecessor.eval v ∧
    (potentialStage x).eval v = x.potential.eval v := by
  obtain ⟨sv, pv, _, pw, vValid, vw⟩ := stageWidths x valid
  obtain ⟨sValid, pValid, _⟩ := stageValidity x valid
  let a := inputStage x
  let s := successorStage x
  let p := predecessorStage x
  let c := potentialStage x
  let pins := vertexPins x
  have initial : a.eval v = v := identityFor_eval _ _ len
  have readS (ws : List Nat) (bounds : ∀ j ∈ ws, j < a.gates.length) :
      ws.map (readWire (s.wires v)) = ws.map (readWire (a.wires v)) :=
    read_before_plug a _ v ws bounds
  have readP (ws : List Nat) (bounds : ∀ j ∈ ws, j < s.gates.length) :
      ws.map (readWire (p.wires v)) = ws.map (readWire (s.wires v)) :=
    read_before_plug (s.withOutputs pins) _ v ws bounds
  have readC (ws : List Nat) (bounds : ∀ j ∈ ws, j < p.gates.length) :
      ws.map (readWire (c.wires v)) = ws.map (readWire (p.wires v)) :=
    read_before_plug (p.withOutputs pins) _ v ws bounds
  have atS (j : Nat) (h : j ∈ pins) : j < s.gates.length :=
    (vertexBound x j h).trans_le (inputStage_le x)
  have atP (j : Nat) (h : j ∈ pins) : j < p.gates.length :=
    (atS j h).trans_le (successorStage_le x)
  have pinsEq : pins.map (readWire (c.wires v)) = v := by
    rw [readC _ atP, readP _ atS, readS _ (vertexBound x)]
    exact initial
  have sEval : s.eval v = x.line.successor.eval v := by
    rw [show s = a.plug x.line.successor from rfl,
      eval_plug a _ v (identityFor_valid _) sv (vertexLength x), initial]
  have sRead : s.outputs.map (readWire (c.wires v)) = x.line.successor.eval v := by
    have bounds := pins_bounded s sValid
    rw [readC _ (fun j h => (bounds j h).trans_le (successorStage_le x)), readP _ bounds]
    exact sEval
  have pEval : p.eval v = x.line.predecessor.eval v := by
    rw [show p = (s.withOutputs pins).plug x.line.predecessor from rfl,
      eval_plug _ _ v (withOutputs_valid _ _ sValid atS) pv ((vertexLength x).trans pw)]
    change x.line.predecessor.eval (pins.map (readWire (s.wires v))) = _
    rw [← readP _ atS, ← readC _ atP, pinsEq]
  have pRead : p.outputs.map (readWire (c.wires v)) = x.line.predecessor.eval v := by
    rw [readC _ (pins_bounded p pValid)]
    exact pEval
  refine ⟨pinsEq, sRead, pRead, ?_⟩
  change c.eval v = x.potential.eval v
  rw [show c = (p.withOutputs pins).plug x.potential from rfl,
    eval_plug _ _ v (withOutputs_valid _ _ pValid atP) vValid ((vertexLength x).trans vw)]
  change x.potential.eval (pins.map (readWire (p.wires v))) = _
  rw [← readC _ atP, pinsEq]

private theorem isolatedStage_eval (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (v : Bits) (len : v.length = x.line.successor.inputWidth) :
    let c := potentialStage x
    (isolatedStage x).wires v = c.wires v ++
      [x.line.successor.eval v == v, x.line.predecessor.eval v == v, isolated x v] := by
  obtain ⟨pins, s, p, _⟩ := stageReads x valid v len
  obtain ⟨_, predValid, _⟩ := stageValidity x valid
  let c := potentialStage x
  let old := c.wires v
  let e1 := x.line.successor.eval v == v
  let e2 := x.line.predecessor.eval v == v
  have read1 : (BooleanGate.equal (successorStage x).outputs (vertexPins x)).eval v old = e1 := by
    change ((successorStage x).outputs.map (readWire old) == (vertexPins x).map (readWire old)) = _
    rw [s, pins]
  have read2 : (BooleanGate.equal (predecessorStage x).outputs (vertexPins x)).eval v (old ++ [e1]) = e2 := by
    change ((predecessorStage x).outputs.map (readWire (old ++ [e1])) ==
      (vertexPins x).map (readWire (old ++ [e1]))) = _
    rw [readWire_map_append_lt, readWire_map_append_lt, p, pins]
    · intro j hj
      exact (vertexBound x j hj).trans_le
        (((inputStage_le x).trans (successorStage_le x)).trans
          ((predecessorStage_le x).trans (wires_length c v).symm.le))
    · intro j hj
      exact (pins_bounded _ predValid j hj).trans_le
        ((predecessorStage_le x).trans (wires_length c v).symm.le)
  have stageOne : (onSuccessor x).wires v = old ++ [e1] := by
    unfold onSuccessor
    rw [wires_emit]
    change old ++ [_] = _
    rw [read1]
  have stageTwo : (onPredecessor x).wires v = old ++ [e1, e2] := by
    unfold onPredecessor
    rw [wires_emit, stageOne, read2, List.append_assoc]
    rfl
  have oldLen : old.length = c.gates.length := wires_length _ _
  have read0 : readWire (old ++ [e1, e2]) c.gates.length = e1 := by
    rw [← oldLen]
    simpa only [Nat.add_zero] using
      (readWire_append_add old [e1, e2] 0).trans (show readWire [e1, e2] 0 = e1 from rfl)
  have readNext : readWire (old ++ [e1, e2]) (c.gates.length + 1) = e2 := by
    rw [← oldLen, readWire_append_add]
    rfl
  unfold isolatedStage
  rw [wires_emit, stageTwo, List.append_assoc]
  change old ++ [e1, e2, readWire (old ++ [e1, e2]) c.gates.length &&
    readWire (old ++ [e1, e2]) (c.gates.length + 1)] = _
  rw [read0, readNext]
  rfl

theorem build_layout (x : EndOfPotentialLine.Instance) (valid : x.valid = true) :
    Layout x (build x) := by
  obtain ⟨sValid, _, pValid⟩ := stageValidity x valid
  let p := potentialStage x
  let c := isolatedStage x
  let flag := (onPredecessor x).gates.length
  let zeroIndex := c.gates.length
  let z := c.emit (.const false)
  let bits := vertexPins x
  let zeros := bits.map (fun _ => zeroIndex)
  let succPins := (successorStage x).outputs
  let n := z.emitSelectors flag zeros succPins
  let out := c.emitNots p.outputs
  have cLen : c.gates.length = p.gates.length + 3 := isolatedStage_length x
  have flagEq : flag = p.gates.length + 2 := by
    simp [flag, p, onPredecessor, onSuccessor, emit]
  have flagBound : flag < c.gates.length := by omega
  have zLen : z.gates.length = zeroIndex + 1 := by simp [z, emit, zeroIndex]
  have pLe : p.gates.length ≤ c.gates.length := by omega
  have cLe : c.gates.length ≤ z.gates.length := by omega
  have cValid := isolatedStage_valid x valid
  have zValid : z.valid = true := emit_valid c _ cValid rfl
  have sBound (j : Nat) (hj : j ∈ succPins) : j < p.gates.length :=
    (pins_bounded _ sValid j hj).trans_le ((successorStage_le x).trans (predecessorStage_le x))
  have pBound := pins_bounded p pValid
  have zerosBound (j : Nat) (hj : j ∈ zeros) : j < z.gates.length := by
    obtain ⟨_, _, eq⟩ := List.mem_map.mp hj
    omega
  have nValid : n.valid = true := emitSelectors_valid z flag zeros succPins zValid (flagBound.trans_le cLe)
    zerosBound (fun j hj => (sBound j hj).trans_le (pLe.trans cLe))
  have outValid := emitNots_valid c p.outputs cValid (fun j hj => (pBound j hj).trans_le pLe)
  have outLe : c.gates.length ≤ out.gates.length := by simp [out, emitNots]
  have outWithFlag : (out.withOutputs (flag :: out.outputs)).valid = true := by
    apply withOutputs_valid _ _ outValid
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact flagBound.trans_le outLe
    · exact pins_bounded _ outValid _ h
  have width := vertexLength x
  have succWidth := successorLength x valid
  have zerosWidth : zeros.length = x.line.successor.inputWidth := by simpa [zeros, bits] using width
  have nWidth : n.outputWidth = x.line.successor.inputWidth := by
    change ((List.range (selectors flag zeros succPins).length).map _).length = _
    simp only [List.length_map, List.length_range, selectors, List.length_zip]
    exact congrArg₂ min zerosWidth succWidth |>.trans (min_self _)
  have nSelf : n.validSelfMap = true := by
    have h : n.inputWidth = n.outputWidth := nWidth.symm
    simp [validSelfMap, nValid, h]
  have layoutValid : (build x).valid = true := by
    change (n.validSelfMap && (out.withOutputs (flag :: out.outputs)).valid &&
      n.inputWidth == (out.withOutputs (flag :: out.outputs)).inputWidth) = true
    have h : n.inputWidth = (out.withOutputs (flag :: out.outputs)).inputWidth := rfl
    simp [nSelf, outWithFlag, h]
  refine ⟨layoutValid, rfl, ?_, ?_⟩
  · intro v hv
    obtain ⟨_, sRead, _, _⟩ := stageReads x valid v hv
    have data := isolatedStage_eval x valid v hv
    have flagValue : readWire (c.wires v) flag = isolated x v := by
      rw [data, flagEq, ← wires_length p v]
      exact (readWire_append_add _ _ 2).trans rfl
    have hFlag : readWire (z.wires v) flag = isolated x v :=
      (read_emit_lt c _ v flag flagBound).trans flagValue
    have trueValue : zeros.map (readWire (z.wires v)) = x.line.zero := by
      have zread : readWire (z.wires v) zeroIndex = false := read_emit_last _ _ _
      unfold zeros
      rw [List.map_map]
      change (bits.map (fun _ => readWire (z.wires v) zeroIndex)) = _
      simp only [zread, EndOfLine.Instance.zero, BooleanCircuit.zero, List.map_const']
      change bits.length = x.line.successor.inputs.length at width
      rw [width]
    have falseValue : succPins.map (readWire (z.wires v)) = x.line.successor.eval v := by
      rw [map_read_emit _ _ _ _ (fun j hj => (sBound j hj).trans_le pLe),
        data, readWire_map_append_lt, sRead]
      intro j hj
      simpa only [wires_length] using sBound j hj
    change n.eval v = next x v
    rw [emitSelectors_eval _ _ _ _ _ (flagBound.trans_le cLe) zerosBound
      (fun j hj => (sBound j hj).trans_le (pLe.trans cLe)) (zerosWidth.trans succWidth.symm),
      hFlag, trueValue, falseValue]
    rfl
  · intro v hv
    obtain ⟨_, _, _, pEval⟩ := stageReads x valid v hv
    have data := isolatedStage_eval x valid v hv
    have flagValue : readWire (c.wires v) flag = isolated x v := by
      rw [data, flagEq, ← wires_length p v]
      exact (readWire_append_add _ _ 2).trans rfl
    have flag' : readWire (out.wires v) flag = isolated x v := by
      rw [emitNots_wires _ _ _ (fun j hj => (pBound j hj).trans_le pLe), readWire_append_lt, flagValue]
      simpa only [wires_length] using flagBound
    have semantics : out.eval v = (x.potential.eval v).map Bool.not := by
      rw [emitNots_eval _ _ _ (fun j hj => (pBound j hj).trans_le pLe), data, readWire_map_append_lt]
      change (p.eval v).map Bool.not = _
      · rw [pEval]
      · simpa only [wires_length] using pBound
    change readWire (out.wires v) flag :: out.eval v = _
    rw [flag', semantics]
    rfl

end TFNP.EndOfPotentialLineToLocalOpt
