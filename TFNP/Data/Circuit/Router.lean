import TFNP.Data.Circuit.StaticBlock
import TFNP.Data.Circuit.Wiring

/-!
# Routing Boolean wires by destination

Each input wire names one destination. An output is true if any of
its incoming wires is true. In particular, routing a one-hot head
places its unique true bit at the specified new head position.
-/

namespace TFNP.BooleanCircuit

def incoming (routes : List Nat) (destination : Nat) : List Nat :=
  routes.zipIdx.filterMap fun (target,wire) => if target == destination then some wire else none

def routingZero (routes : List Nat) : BooleanCircuit :=
  (identityFor (routes.map fun _ => ())).emit (.const false)

def routingTests (routes : List Nat) (ports : List Unit) : List BooleanGate :=
  (List.range ports.length).map fun target =>
    let sources := incoming routes target
    .equal sources (sources.map fun _ => routes.length)

def routingInverters (routes : List Nat) (ports : List Unit) : List BooleanGate :=
  (List.range ports.length).map fun i => .not (routes.length+1+i)

def routingCircuit (input : List Nat × List Unit) : BooleanCircuit :=
  let (routes,ports) := input
  let base := routingZero routes
  ⟨base.inputs, base.gates ++ routingTests routes ports ++ routingInverters routes ports,
    (List.range ports.length).map (fun i => routes.length+1+ports.length+i)⟩

theorem incoming_lt (routes : List Nat) (destination i : Nat) (member : i ∈ incoming routes destination) :
    i < routes.length := by
  obtain ⟨⟨target,wire⟩, here, selected⟩ := List.mem_filterMap.mp member
  have index := (List.mem_zipIdx' here).1
  change (if (target == destination) = true then some wire else none) = some i at selected
  split at selected
  · have same := Option.some.inj selected
    exact same ▸ index
  · cases selected

@[simp] theorem routingZero_gates_length (routes : List Nat) :
    (routingZero routes).gates.length = routes.length+1 := by
  simp only [routingZero, emit, identityFor,List.length_append,List.length_map,List.length_range,
    List.length_cons,List.length_nil, Nat.zero_add]

private theorem routingZero_valid (routes : List Nat) : (routingZero routes).valid = true :=
  emit_valid _ _ (identityFor_valid _) rfl

private theorem routingTests_ready (routes : List Nat) (ports : List Unit) (gate : BooleanGate)
    (present : gate ∈ routingTests routes ports) :
    gate.ready routes.length (routes.length+1) = true := by
  obtain ⟨target, _, rfl⟩ := List.mem_map.mp present
  simp only [BooleanGate.ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨fun i h => (incoming_lt routes target i h).trans (Nat.lt_succ_self _), ?_⟩
  intro i h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact Nat.lt_succ_self _

private theorem routingInverters_ready (routes : List Nat) (ports : List Unit) (gate : BooleanGate)
    (present : gate ∈ routingInverters routes ports) :
    gate.ready routes.length (routes.length+1+ports.length) = true := by
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp present
  simpa only [BooleanGate.ready, decide_eq_true_eq] using Nat.add_lt_add_left (List.mem_range.mp inside) (routes.length+1)

theorem routingCircuit_valid (routes : List Nat) (ports : List Unit) :
    (routingCircuit (routes,ports)).valid = true := by
  have baseValid := routingZero_valid routes
  simp only [valid,Bool.and_eq_true] at baseValid
  have baseInput : (routingZero routes).inputWidth = routes.length := by
    simp [routingZero, emit, identityFor, inputWidth]
  simp only [routingCircuit,valid,Bool.and_eq_true, List.all_eq_true]
  constructor
  · change validGates (routingZero routes).inputWidth 0
      ((routingZero routes).gates ++ routingTests routes ports ++ routingInverters routes ports) = true
    rw [validGates_append, validGates_append, Nat.zero_add, Nat.zero_add, baseValid.1, Bool.true_and,
      routingZero_gates_length, baseInput]
    rw [validGates_staticBlock _ _ _ (routingTests_ready routes ports), Bool.true_and]
    rw [List.length_append, routingZero_gates_length, show (routingTests routes ports).length = ports.length
      from (List.length_map _).trans List.length_range]
    exact validGates_staticBlock _ _ _ (routingInverters_ready routes ports)
  · intro wire present
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp present
    apply decide_eq_true
    simpa only [List.length_append, routingZero_gates_length, routingTests, routingInverters,
      List.length_map,List.length_range] using Nat.add_lt_add_left (List.mem_range.mp inside)
        (routes.length+1+ports.length)

def routingValue (routes : List Nat) (ports : List Unit) (input : Bits) : Bits :=
  (List.range ports.length).map fun target => (incoming routes target).any (readWire input)

private theorem not_beq_falseRepeat (bits : Bits) :
    Bool.not (bits == bits.map (fun _ => false)) = bits.any id := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    cases b
    · exact ih
    · rfl

private theorem routingZero_wires (routes : List Nat) (input : Bits) (width : input.length = routes.length) :
    (routingZero routes).wires input = input ++ [false] := by
  let base := identityFor (routes.map fun _ => ())
  have h := identityFor_eval (routes.map fun _ => ()) input (by simpa only [List.length_map] using width)
  change (List.range (routes.map fun _ => ()).length).map (readWire (base.wires input)) = input at h
  have length : (base.wires input).length = routes.length := by
    simp [base, wires, identityFor]
  have wiresEq : base.wires input = input := by
    rwa [List.length_map, ← length, readRange] at h
  change evalGates input [] (base.gates ++ [.const false]) = input ++ [false]
  rw [evalGates_append]
  change evalGates input (base.wires input) [.const false] = _
  rw [wiresEq]
  rfl

theorem routingCircuit_eval (routes : List Nat) (ports : List Unit) (input : Bits) (width : input.length = routes.length) :
    (routingCircuit (routes,ports)).eval input = routingValue routes ports input := by
  let base := routingZero routes
  let prefixWires := input ++ [false]
  let tests := routingTests routes ports
  let inverters := routingInverters routes ports
  let checked := tests.map (fun gate => gate.eval input prefixWires)
  have initial : evalGates input [] base.gates = prefixWires := routingZero_wires routes input width
  have initWidth : prefixWires.length = routes.length+1 := by simp [prefixWires,width]
  have testReady (gate : BooleanGate) (present : gate ∈ tests) :
      gate.ready input.length prefixWires.length = true := by
    rw [width,initWidth]
    exact routingTests_ready routes ports gate present
  have checkLen : checked.length = ports.length := by
    simp [checked,tests,routingTests]
  have checks : evalGates input prefixWires tests = prefixWires ++ checked := by
    simpa only [List.append_nil, List.nil_append, checked] using evalGates_staticBlock input prefixWires [] tests testReady
  have invReady (gate : BooleanGate) (present : gate ∈ inverters) :
      gate.ready input.length (prefixWires ++ checked).length = true := by
    rw [width,List.length_append,initWidth,checkLen]
    exact routingInverters_ready routes ports gate present
  have negations : evalGates input (prefixWires ++ checked) inverters =
      (prefixWires ++ checked) ++ inverters.map (fun gate => gate.eval input (prefixWires ++ checked)) := by
    simpa only [List.append_nil, List.nil_append] using
      evalGates_staticBlock input (prefixWires ++ checked) [] inverters invReady
  change ((List.range ports.length).map _).map (readWire (evalGates input [] (base.gates++tests++inverters))) = _
  rw [evalGates_append, evalGates_append, initial, checks, negations, List.map_map]
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  change readWire ((prefixWires++checked) ++ inverters.map (fun gate => gate.eval input (prefixWires++checked)))
    (routes.length+1+ports.length+i) = (incoming routes i).any (readWire input)
  have len : (prefixWires ++ checked).length = routes.length+1+ports.length := by
    rw [List.length_append,initWidth,checkLen]
  rw [← len, readWire_append_add]
  have invIndex : i < inverters.length := by simpa only [inverters,routingInverters,List.length_map,List.length_range] using hi
  rw [readWire, List.getElem?_map, List.getElem?_eq_getElem invIndex, Option.map_some, Option.getD_some]
  simp only [inverters, routingInverters,List.getElem_map,List.getElem_range,BooleanGate.eval]
  change Bool.not (readWire (prefixWires ++ checked) (routes.length+1+i)) = _
  rw [← initWidth,readWire_append_add]
  have checkedInside : i < checked.length := checkLen.symm ▸ hi
  rw [readWire,List.getElem?_eq_getElem checkedInside,Option.getD_some]
  simp only [checked,tests,routingTests,List.getElem_map,List.getElem_range]
  let sources := incoming routes i
  have actual : sources.map (readWire prefixWires) = sources.map (readWire input) := by
    apply readWire_map_append_lt
    exact fun j h => width.symm ▸ incoming_lt routes i j h
  have zero : readWire prefixWires routes.length = false := by
    unfold prefixWires
    rw [← width, show input.length = input.length+0 by omega, readWire_append_add]
    rfl
  change Bool.not ((sources.map (readWire prefixWires)) ==
    (sources.map (fun _ => routes.length)).map (readWire prefixWires)) = _
  rw [actual,List.map_map]
  have zeros : (sources.map ((readWire prefixWires) ∘ fun _ => routes.length)) =
      (sources.map (readWire input)).map (fun _ => false) := by
    rw [List.map_map]
    simp only [Function.comp_def,zero]
  rw [zeros,not_beq_falseRepeat,List.any_map]
  rfl

ptime_compile routingCircuit

end TFNP.BooleanCircuit
