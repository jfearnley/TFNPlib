import TFNP.Data.Circuit.Builder
import TFNP.Reductions.EndOfLineToPigeon.Correctness

/-! # Construct the pigeonhole instance as an explicit gate list -/

namespace TFNP.EndOfLineToPigeon

open BooleanCircuit

private def inputCircuit (x : EndOfLine.Instance) : BooleanCircuit :=
  identityFor x.successor.inputs

private def succCircuit (x : EndOfLine.Instance) : BooleanCircuit :=
  (inputCircuit x).plug x.successor

private def inverseCircuit (x : EndOfLine.Instance) : BooleanCircuit :=
  (succCircuit x).plug x.predecessor

private def redirectCircuit (x : EndOfLine.Instance) : BooleanCircuit :=
  let before := inverseCircuit x
  let condition := before.gates.length
  let tail := selectors condition (succCircuit x).outputs (inputCircuit x).outputs
  ⟨before.inputs,
    before.gates ++ [.equal before.outputs (inputCircuit x).outputs] ++ tail,
    (List.range tail.length).map ((condition + 1) + ·)⟩

def build (x : EndOfLine.Instance) : BooleanCircuit :=
  if x.valid && inverseAt x x.zero then redirectCircuit x else inputCircuit x

private theorem widths (x : EndOfLine.Instance) (h : x.valid = true) :
    x.successor.valid = true ∧ x.predecessor.valid = true ∧
    x.successor.outputWidth = x.successor.inputWidth ∧
    x.predecessor.outputWidth = x.successor.inputWidth ∧
    x.successor.inputWidth = x.predecessor.inputWidth := by
  simp only [EndOfLine.Instance.valid, validSelfMap, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.1.1.2.symm,
    h.1.1.1.2.2.symm.trans h.1.1.2.symm, h.1.1.2⟩

private theorem stages_valid (x : EndOfLine.Instance) (h : x.valid = true) :
    (succCircuit x).valid = true ∧ (inverseCircuit x).valid = true := by
  obtain ⟨sv, pv, sw, _, eq⟩ := widths x h
  have first : (succCircuit x).valid = true := by
    apply valid_plug (inputCircuit x) x.successor (identityFor_valid _) sv
    change (List.range x.successor.inputs.length).length = x.successor.inputs.length
    exact List.length_range
  refine ⟨first, valid_plug _ _ first pv ?_⟩
  change (x.successor.outputs.map _).length = x.predecessor.inputWidth
  rw [List.length_map]
  exact sw.trans eq

private theorem input_stage (x : EndOfLine.Instance) :
    (inputCircuit x).gates.length ≤ (succCircuit x).gates.length := by
  simp only [succCircuit, plug, List.length_append, Nat.le_add_right]

private theorem succ_stage (x : EndOfLine.Instance) :
    (succCircuit x).gates.length ≤ (inverseCircuit x).gates.length := by
  simp only [inverseCircuit, plug, List.length_append, Nat.le_add_right]

private theorem selector_length (x : EndOfLine.Instance) (valid : x.valid = true) :
    (selectors (inverseCircuit x).gates.length (succCircuit x).outputs (inputCircuit x).outputs).length =
      x.successor.inputWidth := by
  have width := (widths x valid).2.2.1
  change x.successor.outputs.length = x.successor.inputWidth at width
  simp [selectors, succCircuit, inputCircuit, plug, identityFor, width, inputWidth]

private theorem redirectCircuit_valid (x : EndOfLine.Instance) (valid : x.valid = true) :
    (redirectCircuit x).validSelfMap = true := by
  obtain ⟨sValid, pValid⟩ := stages_valid x valid
  let a := inputCircuit x
  let s := succCircuit x
  let p := inverseCircuit x
  have hs := pins_bounded s sValid
  have hp := pins_bounded p pValid
  have ha := pins_bounded a (identityFor_valid x.successor.inputs)
  have atCompare := fun i hi => (ha i hi).trans_le ((input_stage x).trans (succ_stage x))
  have atYes := fun i hi => (hs i hi).trans_le (succ_stage x)
  have original : validGates p.inputWidth 0 p.gates = true := by
    have h := pValid
    simp only [BooleanCircuit.valid, Bool.and_eq_true] at h
    exact h.1
  let tail := selectors p.gates.length s.outputs a.outputs
  have len : tail.length = x.successor.inputWidth := selector_length x valid
  change ((validGates p.inputWidth 0 (p.gates ++ [BooleanGate.equal p.outputs a.outputs] ++ tail) &&
      ((List.range tail.length).map ((p.gates.length + 1) + ·)).all
        (fun i => i < (p.gates ++ [BooleanGate.equal p.outputs a.outputs] ++ tail).length)) &&
      p.inputWidth == ((List.range tail.length).map ((p.gates.length + 1) + ·)).length) = true
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [List.append_assoc, validGates_append, Nat.zero_add, original, Bool.true_and]
    simp only [List.singleton_append, validGates, BooleanGate.ready, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨hp, atCompare⟩, valid_selectors p.inputWidth _ _ _ _ (Nat.lt_succ_self _)
      (fun i hi => (atYes i hi).trans (Nat.lt_succ_self _))
      (fun i hi => (atCompare i hi).trans (Nat.lt_succ_self _))⟩
  · simp only [List.all_eq_true, List.mem_map, List.mem_range, List.length_append, List.length_cons,
      List.length_nil, decide_eq_true_eq]
    rintro _ ⟨i, hi, rfl⟩
    omega
  · rw [beq_iff_eq, List.length_map, List.length_range, len]
    rfl


private theorem redirectCircuit_eval (x : EndOfLine.Instance) (valid : x.valid = true)
    (v : Bits) (size : v.length = x.successor.inputWidth) :
    (redirectCircuit x).eval v = redirect x v := by
  obtain ⟨sValid, pValid⟩ := stages_valid x valid
  obtain ⟨sv, pv, sw, _, eq⟩ := widths x valid
  let a := inputCircuit x
  let s := succCircuit x
  let p := inverseCircuit x
  let values := evalGates v [] p.gates
  have valuesLength : values.length = p.gates.length := by simp [values]
  have inputEval : a.eval v = v := identityFor_eval _ _ size
  have succEval : s.eval v = x.successor.eval v := by
    rw [show s = a.plug x.successor from rfl, eval_plug a _ v (identityFor_valid _) sv, inputEval]
    exact List.length_range
  have succWidth : s.outputWidth = x.predecessor.inputWidth := by
    change (x.successor.outputs.map _).length = _
    rw [List.length_map]
    exact sw.trans eq
  have predEval : p.eval v = x.predecessor.eval (x.successor.eval v) := by
    rw [show p = s.plug x.predecessor from rfl, eval_plug s _ v sValid pv succWidth, succEval]
  have ha := pins_bounded a (identityFor_valid x.successor.inputs)
  have hs := pins_bounded s sValid
  have inputRead : a.outputs.map (readWire values) = v := by
    change a.outputs.map (readWire (evalGates v [] (s.plug x.predecessor).gates)) = _
    rw [read_before_plug s _ _ _ (fun i hi => (ha i hi).trans_le (input_stage x))]
    change a.outputs.map (readWire (evalGates v [] (a.plug x.successor).gates)) = _
    rw [read_before_plug a _ _ _ ha]
    exact inputEval
  have succRead : s.outputs.map (readWire values) = x.successor.eval v := by
    change s.outputs.map (readWire (evalGates v [] (s.plug x.predecessor).gates)) = _
    rw [read_before_plug s _ _ _ hs]
    exact succEval
  let test := inverseAt x v
  have testEq : (BooleanGate.equal p.outputs a.outputs).eval v values = test := by
    change (p.outputs.map (readWire values) == a.outputs.map (readWire values)) = _
    rw [inputRead]
    change (p.eval v == v) = _
    rw [predEval]
    rfl
  let before := values ++ [test]
  have tested : readWire before p.gates.length = test := by
    change readWire (values ++ [test]) p.gates.length = _
    rw [← valuesLength]
    simpa only [Nat.add_zero] using (readWire_append_add values [test] 0).trans (show readWire [test] 0 = test from rfl)
  have beforeLength : before.length = p.gates.length + 1 := by simp [before, valuesLength]
  have selects :=
    read_selectors p.gates.length v before s.outputs a.outputs
      (by rw [beforeLength]; omega)
      (by intro i hi; rw [beforeLength]; exact ((hs i hi).trans_le (succ_stage x)).trans (Nat.lt_succ_self _))
      (by intro i hi; rw [beforeLength]; exact
        ((ha i hi).trans_le ((input_stage x).trans (succ_stage x))).trans (Nat.lt_succ_self _))
  let selected := (s.outputs.zip a.outputs).map fun (y, n) =>
    if readWire before p.gates.length then readWire before y else readWire before n
  let gates := selectors p.gates.length s.outputs a.outputs
  have selectedLength : selected.length = gates.length := by simp [selected, gates, selectors]
  change ((List.range gates.length).map ((p.gates.length + 1) + ·)).map
    (readWire (evalGates v [] ((p.gates ++ [BooleanGate.equal p.outputs a.outputs]) ++ gates))) = _
  rw [evalGates_append, evalGates_append]
  change ((List.range gates.length).map ((p.gates.length + 1) + ·)).map
    (readWire (evalGates v (values ++ [(BooleanGate.equal p.outputs a.outputs).eval v values]) gates)) = _
  rw [testEq]
  change ((List.range gates.length).map ((p.gates.length + 1) + ·)).map
    (readWire (evalGates v before gates)) = _
  rw [selects]
  change ((List.range gates.length).map ((p.gates.length + 1) + ·)).map
    (readWire (before ++ selected)) = _
  rw [List.map_map, ← beforeLength]
  have read : readWire (before ++ selected) ∘ (before.length + ·) = readWire selected :=
    funext (readWire_append_add before selected)
  rw [read, ← selectedLength, readRange]
  have sameLength : s.outputs.length = a.outputs.length := by
    change (x.successor.outputs.map _).length = (List.range x.successor.inputs.length).length
    rw [List.length_map, List.length_range]
    exact sw
  have firstReads : a.outputs.map (readWire before) = v := by
    change a.outputs.map (readWire (values ++ [test])) = _
    rw [readWire_map_append_lt, inputRead]
    intro i hi
    rw [valuesLength]
    exact (ha i hi).trans_le ((input_stage x).trans (succ_stage x))
  have secondReads : s.outputs.map (readWire before) = x.successor.eval v := by
    change s.outputs.map (readWire (values ++ [test])) = _
    rw [readWire_map_append_lt, succRead]
    intro i hi
    rw [valuesLength]
    exact (hs i hi).trans_le (succ_stage x)
  unfold redirect
  dsimp only [selected]
  rw [tested]
  change _ = if test then _ else _
  cases testCases : test with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (s.outputs.zip a.outputs).map (readWire before ∘ Prod.snd) = v
    rw [← List.map_map, List.map_snd_zip, firstReads]
    omega
  | true =>
    simp only [↓reduceIte]
    change (s.outputs.zip a.outputs).map (readWire before ∘ Prod.fst) = x.successor.eval v
    rw [← List.map_map, List.map_fst_zip, secondReads]
    omega

theorem build_correct (x : EndOfLine.Instance) (valid : x.valid = true)
    (start : inverseAt x x.zero = true) :
    (build x).validSelfMap = true ∧ (build x).inputWidth = x.successor.inputWidth ∧
      ∀ v, v.length = x.successor.inputWidth → (build x).eval v = redirect x v := by
  simp only [build, valid, start, Bool.and_true, ↓reduceIte]
  exact ⟨redirectCircuit_valid x valid, rfl, redirectCircuit_eval x valid⟩

end TFNP.EndOfLineToPigeon
