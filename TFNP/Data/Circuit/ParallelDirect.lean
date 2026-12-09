import TFNP.Data.Circuit.WireProjection

/-! # Combining any list of circuits on one common input -/

namespace TFNP.BooleanCircuit

private def emptyChild : BooleanCircuit := ⟨[],[],[]⟩

private def priorGates (parts : List BooleanCircuit) (i : Nat) : Nat :=
  ((parts.take i).map (fun c => c.gates.length)).sum

private def directGates (start : Nat) (pins : List Nat) (parts : List BooleanCircuit) : List BooleanGate :=
  (List.range parts.length).flatMap fun i =>
    inlineGates (start+priorGates parts i) pins (parts[i]?.getD emptyChild).gates

private def directOutputs (start : Nat) (parts : List BooleanCircuit) : List Nat :=
  (List.range parts.length).flatMap fun i =>
    (parts[i]?.getD emptyChild).outputs.map ((start+priorGates parts i) + ·)

private def appendDirect (base : BooleanCircuit) (pins : List Nat) (parts : List BooleanCircuit) : BooleanCircuit :=
  ⟨base.inputs,base.gates ++ directGates base.gates.length pins parts,
    base.outputs ++ directOutputs base.gates.length parts⟩

def parallelDirect (input : List Unit × List BooleanCircuit) : BooleanCircuit :=
  let (ports,parts) := input
  appendDirect ((identityFor ports).withOutputs []) (List.range ports.length) parts

private def appendChild (base : BooleanCircuit) (pins : List Nat) (child : BooleanCircuit) : BooleanCircuit :=
  let added := (base.withOutputs pins).plug child
  added.withOutputs (base.outputs ++ added.outputs)

private theorem directGates_cons (start : Nat) (pins : List Nat) (child : BooleanCircuit)
    (parts : List BooleanCircuit) :
    directGates start pins (child::parts) =
      inlineGates start pins child.gates ++ directGates (start+child.gates.length) pins parts := by
  unfold directGates
  rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  simp only [priorGates,List.take_zero,List.map_nil,List.sum_nil,Nat.add_zero,List.getElem?_cons_zero,
    Option.getD_some,List.take_succ_cons,List.map_cons,List.sum_cons,
    List.getElem?_cons_succ,Nat.add_assoc]

private theorem directOutputs_cons (start : Nat) (child : BooleanCircuit) (parts : List BooleanCircuit) :
    directOutputs start (child::parts) =
      child.outputs.map (start + ·) ++ directOutputs (start+child.gates.length) parts := by
  unfold directOutputs
  rw [List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
  simp only [priorGates,List.take_zero,List.map_nil,List.sum_nil,Nat.add_zero,List.getElem?_cons_zero,
    Option.getD_some,List.take_succ_cons,List.map_cons,List.sum_cons,
    List.getElem?_cons_succ,Nat.add_assoc]

private theorem appendDirect_cons (base : BooleanCircuit) (pins : List Nat) (child : BooleanCircuit)
    (parts : List BooleanCircuit) :
    appendDirect base pins (child::parts) = appendDirect (appendChild base pins child) pins parts := by
  have size : (appendChild base pins child).gates.length = base.gates.length+child.gates.length := by
    simp [appendChild,withOutputs,plug,inlineGates]
  unfold appendDirect
  rw [size, directGates_cons, directOutputs_cons]
  simp only [appendChild,withOutputs,plug,List.append_assoc]

private theorem appendChild_correct (base child : BooleanCircuit) (pins : List Nat) (v : Bits)
    (baseValid : base.valid = true) (childValid : child.valid = true)
    (onPins : ∀ i ∈ pins, i < base.gates.length) (wires : pins.length = child.inputWidth) :
    (appendChild base pins child).valid = true ∧
      (appendChild base pins child).inputWidth = base.inputWidth ∧
      (∀ i ∈ pins, i < (appendChild base pins child).gates.length) ∧
      pins.map (readWire ((appendChild base pins child).wires v)) = pins.map (readWire (base.wires v)) ∧
      (appendChild base pins child).eval v = base.eval v ++ child.eval (pins.map (readWire (base.wires v))) := by
  let sub := base.withOutputs pins
  let joined := sub.plug child
  have joinedValid := valid_plug sub child (withOutputs_valid _ _ baseValid onPins) childValid wires
  have grows : base.gates.length ≤ joined.gates.length := by
    simp only [joined,sub,withOutputs,plug,List.length_append,Nat.le_add_right]
  have oldReady (i : Nat) (h : i ∈ base.outputs) : i < joined.gates.length :=
    (pins_bounded base baseValid i h).trans_le grows
  have outputReady (i : Nat) (h : i ∈ (appendChild base pins child).outputs) : i < joined.gates.length := by
    rcases List.mem_append.mp h with h | h
    · exact oldReady i h
    · exact pins_bounded joined joinedValid i h
  have unchanged (qs : List Nat) (bounded : ∀ i ∈ qs, i < base.gates.length) :
      qs.map (readWire (joined.wires v)) = qs.map (readWire (base.wires v)) :=
    read_before_plug sub child v qs bounded
  have runChild := eval_plug sub child v (withOutputs_valid _ _ baseValid onPins) childValid wires
  refine ⟨withOutputs_valid joined _ joinedValid outputReady,rfl,fun i h => (onPins i h).trans_le grows,
    unchanged pins onPins,?_⟩
  change (base.outputs ++ joined.outputs).map (readWire (joined.wires v)) = _
  rw [List.map_append,unchanged base.outputs (pins_bounded base baseValid)]
  exact congrArg (base.eval v ++ ·) runChild

private theorem appendDirect_correct (base : BooleanCircuit) (pins : List Nat)
    (parts : List BooleanCircuit) (v : Bits) (baseValid : base.valid = true)
    (onPins : ∀ i ∈ pins, i < base.gates.length)
    (partsValid : ∀ c ∈ parts, c.valid = true ∧ pins.length = c.inputWidth) :
    (appendDirect base pins parts).valid = true ∧
      (appendDirect base pins parts).inputWidth = base.inputWidth ∧
      (appendDirect base pins parts).eval v =
        base.eval v ++ parts.flatMap (·.eval (pins.map (readWire (base.wires v)))) := by
  induction parts generalizing base with
  | nil =>
    have eq : appendDirect base pins [] = base := by simp [appendDirect,directGates,directOutputs]
    simp [eq,baseValid]
  | cons head tail ih =>
    obtain ⟨headValid,headSize⟩ := partsValid head (List.mem_cons_self ..)
    obtain ⟨closed,width,ready,kept,values⟩ :=
      appendChild_correct base head pins v baseValid headValid onPins headSize
    rw [appendDirect_cons]
    have rest := ih (appendChild base pins head) closed ready (fun c h => partsValid c (List.mem_cons_of_mem _ h))
    refine ⟨rest.1,rest.2.1.trans width,?_⟩
    rw [rest.2.2,kept,values,List.flatMap_cons,List.append_assoc]

theorem parallelDirect_correct (ports : List Unit) (parts : List BooleanCircuit) (v : Bits)
    (width : v.length = ports.length)
    (partsValid : ∀ c ∈ parts, c.valid = true ∧ c.inputWidth = ports.length) :
    (parallelDirect (ports,parts)).valid = true ∧
      (parallelDirect (ports,parts)).inputWidth = ports.length ∧
      (parallelDirect (ports,parts)).eval v = parts.flatMap (·.eval v) := by
  let start := (identityFor ports).withOutputs []
  let pins := List.range ports.length
  have ready (i : Nat) (h : i ∈ pins) : i < start.gates.length := by
    simpa only [start,withOutputs,identityFor,List.length_map,List.length_range] using List.mem_range.mp h
  have consumes (c : BooleanCircuit) (h : c ∈ parts) : c.valid = true ∧ pins.length = c.inputWidth :=
    ⟨(partsValid c h).1,by simpa only [pins,List.length_range] using (partsValid c h).2.symm⟩
  have combined := appendDirect_correct start pins parts v
    (withOutputs_valid _ _ (identityFor_valid _) (by simp)) ready consumes
  refine ⟨combined.1,combined.2.1,?_⟩
  have allPins : pins.map (readWire (start.wires v)) = v := identityFor_eval ports v width
  rw [parallelDirect,combined.2.2,allPins]
  rfl

ptime_compile parallelDirect

end TFNP.BooleanCircuit
