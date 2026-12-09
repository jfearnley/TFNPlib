import TFNP.Data.Circuit.GateBlock
import TFNP.Data.Circuit.OneHot

/-!
# Reading a bank of wires through a one-hot mask

For every cell form the conjunction of its head bit and its data bit.
The disjunction of those conjunctions reads the selected cell.
-/

namespace TFNP.BooleanCircuit

def maskedRead (input : List Unit × List (Nat × Nat)) : BooleanCircuit :=
  let (ports,cells) := input
  let headMask := gateBlock (ports,cells.map fun (head,value) => BooleanGate.and head value)
  headMask.plug (routingCircuit (cells.map fun _ => 0,[()]))

private theorem all_routes_zero (xs : List α) :
    incoming (xs.map fun _ => 0) 0 = List.range xs.length := by
  have zipped : (xs.map fun _ => (0 : Nat)).zipIdx =
      (List.range xs.length).map (fun i => (0,i)) := by
    apply List.ext_getElem
    · simp
    · intro i ha hb
      simp only [List.getElem_zipIdx,Nat.zero_add,List.getElem_map,List.getElem_range]
  simp only [incoming,zipped,List.filterMap_map,Function.comp_def,beq_self_eq_true,↓reduceIte,
    List.filterMap_some]

theorem maskedRead_correct (ports : List Unit) (cells : List (Nat × Nat)) (bits : Bits)
    (width : bits.length = ports.length) (bounded : ∀ c ∈ cells, c.1 < ports.length ∧ c.2 < ports.length) :
    (maskedRead (ports,cells)).valid = true ∧
      (maskedRead (ports,cells)).eval bits =
        [cells.any fun (head,value) => readWire bits head && readWire bits value] := by
  let gates := cells.map fun (head,value) => BooleanGate.and head value
  let mask := gateBlock (ports,gates)
  let routes := cells.map fun _ => (0 : Nat)
  have ready (gate : BooleanGate) (present : gate ∈ gates) :
      gate.ready ports.length ports.length = true := by
    obtain ⟨⟨h,v⟩,there,rfl⟩ := List.mem_map.mp present
    simpa only [BooleanGate.ready,Bool.and_eq_true,decide_eq_true_eq] using bounded _ there
  have validMask := gateBlock_valid ports gates ready
  have maskWidth : mask.outputWidth = cells.length := by simp [mask,gateBlock,gates,outputWidth]
  have readyRoute := routingCircuit_valid routes [()]
  have routeWidth : (routingCircuit (routes,[()])).inputWidth = routes.length := by
    simp [routingCircuit,routingZero,emit,identityFor, inputWidth]
  have shape : mask.outputWidth = (routingCircuit (routes,[()])).inputWidth := by
    rw [maskWidth,routeWidth]
    simp [routes]
  have values := gateBlock_eval ports gates bits width ready
  have masksLength : (mask.eval bits).length = routes.length := by
    rw [eval_length, maskWidth]
    simp [routes]
  refine ⟨valid_plug _ _ validMask readyRoute shape,?_⟩
  change (mask.plug (routingCircuit (routes,[()]))).eval bits = _
  rw [eval_plug _ _ _ validMask readyRoute shape, routingCircuit_eval routes [()] _ masksLength]
  simp only [routingValue, List.length_cons,List.length_nil,List.range_succ,List.range_zero,
    List.nil_append,List.map_singleton]
  simp only [routes, all_routes_zero]
  have readAll : (List.range cells.length).map (readWire (mask.eval bits)) = mask.eval bits := by
    rw [← maskWidth, ← eval_length mask bits, readRange]
  change [(List.range cells.length).any (readWire (mask.eval bits))] = _
  have mappedAny : ((List.range cells.length).map (readWire (mask.eval bits))).any id =
      (List.range cells.length).any (readWire (mask.eval bits)) :=
    List.any_map
  rw [readAll] at mappedAny
  rw [← mappedAny]
  rw [show mask.eval bits = _ from values]
  simp only [gates, List.map_map, List.any_map,Function.comp_def,BooleanGate.eval,readWire,id_eq]

ptime_compile maskedRead

end TFNP.BooleanCircuit
