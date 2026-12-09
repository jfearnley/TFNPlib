import TFNP.Data.Circuit.StaticBlock
import TFNP.Data.Circuit.Wiring

/-! # Building a circuit from gates that read only its input wires -/

namespace TFNP.BooleanCircuit

def gateBlock (input : List Unit × List BooleanGate) : BooleanCircuit :=
  let (ports,gates) := input
  let base := identityFor ports
  ⟨ports,base.gates ++ gates,(List.range gates.length).map (ports.length + ·)⟩

theorem gateBlock_valid (ports : List Unit) (gates : List BooleanGate)
    (ready : ∀ gate ∈ gates, gate.ready ports.length ports.length = true) :
    (gateBlock (ports,gates)).valid = true := by
  have base := (Bool.and_eq_true_iff.mp (identityFor_valid ports)).1
  have length : (identityFor ports).gates.length = ports.length := by simp [identityFor]
  simp only [gateBlock, valid, inputWidth, validGates_append, length, Nat.zero_add,
    Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq,
    List.length_append]
  refine ⟨⟨base, validGates_staticBlock _ _ _ ready⟩, ?_⟩
  rintro wire ⟨i, hi,rfl⟩
  exact Nat.add_lt_add_left hi _

theorem gateBlock_eval (ports : List Unit) (gates : List BooleanGate) (input : Bits)
    (width : input.length = ports.length)
    (ready : ∀ gate ∈ gates, gate.ready ports.length ports.length = true) :
    (gateBlock (ports,gates)).eval input = gates.map (fun g => g.eval input input) := by
  let base := identityFor ports
  have wireLength : (base.wires input).length = ports.length := by
    rw [wires_length]
    simp [base, identityFor]
  have prefix_eq : base.wires input = input := by
    have reads : (List.range ports.length).map (readWire (base.wires input)) = input :=
      identityFor_eval ports input width
    rw [← wireLength, readRange] at reads
    exact reads
  have evalGates_eq : evalGates input input gates =
      input ++ gates.map (fun gate => gate.eval input input) := by
    simpa only [List.append_nil,List.nil_append] using
      evalGates_staticBlock input input [] gates (by simpa only [width] using ready)
  change ((List.range gates.length).map (ports.length + ·)).map
    (readWire (evalGates input [] (base.gates ++ gates))) = _
  rw [evalGates_append]
  rw [show evalGates input [] base.gates = input from prefix_eq, evalGates_eq, List.map_map, ← width]
  simp only [Function.comp_def, readWire_append_add]
  have count : (gates.map (fun gate => gate.eval input input)).length = gates.length := List.length_map _
  conv_lhs => rw [← count]
  exact readRange _

ptime_compile gateBlock

end TFNP.BooleanCircuit
