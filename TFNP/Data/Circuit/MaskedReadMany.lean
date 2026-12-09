import TFNP.Data.Circuit.MaskedRead

/-!
# Reading several one-hot masks in the same circuit

Each resulting bit is the disjunction of one group's guarded inputs.
The groups share a mask layer and one routing circuit.
-/

namespace TFNP.BooleanCircuit

private def taggedCells (groups : List (List (Nat × Nat))) : List ((Nat × Nat) × Nat) :=
  groups.zipIdx.flatMap (fun (group,dest) => group.map (·,dest))

def maskedReadMany (input : List Unit × List (List (Nat × Nat))) : BooleanCircuit :=
  let (ports,groups) := input
  let cells := taggedCells groups
  let tests := gateBlock (ports,cells.map (fun ((head,value),_) => BooleanGate.and head value))
  tests.plug (routingCircuit (cells.map Prod.snd,groups.map fun _ => ()))

private theorem mem_taggedCells {groups : List (List (Nat × Nat))} {i : Nat}
    (hi : i < groups.length) (pin : Nat × Nat) :
    (pin,i) ∈ taggedCells groups ↔ pin ∈ groups[i] := by
  simp only [taggedCells,List.mem_flatMap]
  constructor
  · rintro ⟨⟨group,dest⟩,whereGroup,selected⟩
    rcases List.mem_map.mp selected with ⟨cell,there,same⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    have found := List.mem_zipIdx_iff_getElem?.mp whereGroup
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at found
    exact found.symm ▸ there
  · intro there
    refine ⟨(groups[i],i),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi),?_⟩
    exact List.mem_map.mpr ⟨pin,there,rfl⟩

theorem maskedReadMany_correct (ports : List Unit) (groups : List (List (Nat × Nat))) (v : Bits)
    (width : v.length = ports.length)
    (bound : ∀ group ∈ groups, ∀ pin ∈ group, pin.1 < ports.length ∧ pin.2 < ports.length) :
    (maskedReadMany (ports,groups)).valid = true ∧
      (maskedReadMany (ports,groups)).eval v =
        groups.map (fun group => group.any (fun (head,value) => readWire v head && readWire v value)) := by
  let tagged := taggedCells groups
  let testGates := tagged.map (fun ((head,value),_) => BooleanGate.and head value)
  let tests := gateBlock (ports,testGates)
  let routes := tagged.map Prod.snd
  let outputs := groups.map fun _ => ()
  let route := routingCircuit (routes,outputs)
  let signal := fun (p : Nat × Nat) => readWire v p.1 && readWire v p.2
  have ready (g : BooleanGate) (hg : g ∈ testGates) : g.ready ports.length ports.length = true := by
    obtain ⟨⟨pin,i⟩,inTags,rfl⟩ := List.mem_map.mp hg
    have hi : i < groups.length := by
      rcases List.mem_flatMap.mp inTags with ⟨⟨source,index⟩,whereGroup,present⟩
      obtain ⟨p,hp,same⟩ := List.mem_map.mp present
      have eq : index = i := congrArg Prod.snd same
      exact eq ▸ (List.mem_zipIdx' whereGroup).1
    exact (Bool.and_eq_true_iff.mpr ⟨decide_eq_true ((bound _ (List.getElem_mem hi) _ ((mem_taggedCells hi pin).mp inTags)).1),
      decide_eq_true ((bound _ (List.getElem_mem hi) _ ((mem_taggedCells hi pin).mp inTags)).2)⟩)
  have tv := gateBlock_valid ports testGates ready
  have rv := routingCircuit_valid routes outputs
  have connect : tests.outputWidth = route.inputWidth := by simp [tests,route,gateBlock,testGates,
    routingCircuit,routingZero,emit,identityFor,outputWidth,inputWidth,routes]
  have nums : tests.eval v = tagged.map (signal ∘ Prod.fst) := by
    rw [gateBlock_eval ports testGates v width ready]
    simp only [testGates,List.map_map,Function.comp_def,BooleanGate.eval,signal,readWire]
  have amount : (tests.eval v).length = routes.length := by rw [nums]; simp [routes]
  refine ⟨valid_plug _ _ tv rv connect,?_⟩
  change (tests.plug route).eval v = _
  rw [eval_plug _ _ _ tv rv connect, routingCircuit_eval routes outputs _ amount, nums]
  apply List.ext_getElem
  · simp [routingValue,outputs]
  · intro j first second
    have bounded : j < groups.length := by simpa only [List.length_map] using second
    simp only [routingValue,List.getElem_map,List.getElem_range]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨wire,incomingWire,readTrue⟩
      have whereWire := mem_incoming.mp incomingWire
      obtain ⟨routeIdx,arrives⟩ := List.getElem?_eq_some_iff.mp whereWire
      have wi : wire < tagged.length := by simpa only [routes,List.length_map] using routeIdx
      have points : tagged[wire].2 = j := by simpa only [routes,List.getElem_map] using arrives
      have chosen : (tagged[wire].1,j) ∈ tagged := by
        exact (show tagged[wire] = (tagged[wire].1,j) from Prod.ext rfl points) ▸ List.getElem_mem wi
      refine ⟨tagged[wire].1,(mem_taggedCells bounded _).mp chosen,?_⟩
      change signal tagged[wire].1 = true
      simpa only [readWire,List.getElem?_map,List.getElem?_eq_getElem wi,Option.map_some,
        Option.getD_some,Function.comp_def] using readTrue
    · rintro ⟨pin,inGroup,readTrue⟩
      obtain ⟨wire,wi,matchesPin⟩ := List.mem_iff_getElem.mp ((mem_taggedCells bounded _).mpr inGroup)
      have located : tagged[wire]? = some (pin,j) := List.getElem?_eq_some_iff.mpr ⟨wi,matchesPin⟩
      have arrives : routes[wire]? = some j := by
        simp only [routes,List.getElem?_map,located,Option.map_some]
      refine ⟨wire,mem_incoming.mpr arrives,?_⟩
      simp only [readWire,List.getElem?_map,located,Option.map_some,Option.getD_some,Function.comp_def]
      exact readTrue

ptime_compile maskedReadMany

end TFNP.BooleanCircuit
