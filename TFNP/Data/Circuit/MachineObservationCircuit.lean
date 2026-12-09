import TFNP.Data.Circuit.MachineOffsets
import TFNP.Data.Circuit.MaskedReadMany
import TFNP.Data.Circuit.BankRead

/-!
# Reading the machine observation from configuration wires

The state is a projection, and each observed symbol is given by two
masked reads. The input read ignores the two blank boundary cells.
-/

namespace TFNP.MachineWindow

open BooleanCircuit

def Shape.inputReadPairs (s : Shape) : List (List (Nat × Nat)) :=
  let pins := (List.range s.input.length).map fun i => (s.inputHeadStart+(i+1),i)
  [pins.map (fun (h,_) => (h,h)),pins]

def Shape.workReadPairs (s : Shape) (t : Nat) : List (List (Nat × Nat)) :=
  [bankPairs s.workHeadPorts (s.workHeadStart t) (s.workPresentStart t),
   bankPairs s.workHeadPorts (s.workHeadStart t) (s.workDataStart t)]

def Shape.observePairs (s : Shape) : List (List (Nat × Nat)) :=
  s.inputReadPairs ++ (List.range s.tapes.length).flatMap s.workReadPairs

def observationCircuit (s : Shape) : BooleanCircuit :=
  (wireProjection (s.ports,wireBank s.statePorts s.stateStart)).parallel
    (maskedReadMany (s.ports,s.observePairs))

def observationsFromWires (s : Shape) (bits : Bits) : Bits :=
  (wireBank s.statePorts s.stateStart).map (readWire bits) ++
    s.observePairs.map (fun group => group.any (fun (h,d) => readWire bits h && readWire bits d))

private theorem inputHead_end (s : Shape) :
    s.inputHeadStart + s.inputHeadPorts.length ≤ s.ports.length := by
  have room := s.outputHead_bound
  unfold Shape.outputHeadStart Shape.workHeadStart at room
  omega

private theorem inputPairs_bounded (s : Shape) (group : List (Nat × Nat)) (inGroups : group ∈ s.inputReadPairs)
    (pin : Nat × Nat) (present : pin ∈ group) : pin.1 < s.ports.length ∧ pin.2 < s.ports.length := by
  let pins := (List.range s.input.length).map fun i => (s.inputHeadStart+(i+1),i)
  have pair (p : Nat × Nat) (h : p ∈ pins) : p.1 < s.ports.length ∧ p.2 < s.ports.length := by
    obtain ⟨i,within,rfl⟩ := List.mem_map.mp h
    have hi := List.mem_range.mp within
    have room := inputHead_end s
    rw [Shape.inputsWidth] at room
    omega
  have pick : group = pins.map (fun (h,_) => (h,h)) ∨ group = pins := by
    simpa only [Shape.inputReadPairs,List.mem_cons,List.not_mem_nil,or_false] using inGroups
  rcases pick with rfl | rfl
  · obtain ⟨p,h,rfl⟩ := List.mem_map.mp present
    exact ⟨(pair p h).1,(pair p h).1⟩
  · exact pair pin present

private theorem workPairs_bounded (s : Shape) (t : Nat) (tape : t < s.tapes.length)
    (group : List (Nat × Nat)) (inGroups : group ∈ s.workReadPairs t)
    (pin : Nat × Nat) (present : pin ∈ group) : pin.1 < s.ports.length ∧ pin.2 < s.ports.length := by
  have haveAll := s.workData_bound t tape
  have room := s.outputHead_bound
  have geometry (i : Nat) (hi : i < s.workHeadPorts.length) :
      s.workHeadStart t+i < s.ports.length ∧
      s.workPresentStart t+i < s.ports.length ∧ s.workDataStart t+i < s.ports.length := by
    unfold Shape.workDataStart Shape.workPresentStart at haveAll ⊢
    omega
  simp only [Shape.workReadPairs,List.mem_cons,List.not_mem_nil,or_false] at inGroups
  rcases inGroups with rfl | rfl
  · obtain ⟨i,within,rfl⟩ := List.mem_map.mp present
    exact ⟨(geometry i (List.mem_range.mp within)).1,(geometry i (List.mem_range.mp within)).2.1⟩
  · obtain ⟨i,within,rfl⟩ := List.mem_map.mp present
    exact ⟨(geometry i (List.mem_range.mp within)).1,(geometry i (List.mem_range.mp within)).2.2⟩

theorem observationCircuit_correct (s : Shape) (bits : Bits) (width : bits.length = s.ports.length) :
    (observationCircuit s).valid = true ∧
      (observationCircuit s).eval bits = observationsFromWires s bits := by
  let state := wireProjection (s.ports,wireBank s.statePorts s.stateStart)
  let observe := maskedReadMany (s.ports,s.observePairs)
  have stateReady (pin : Nat) (present : pin ∈ wireBank s.statePorts s.stateStart) : pin < s.ports.length := by
    obtain ⟨i,within,rfl⟩ := List.mem_map.mp present
    have room := inputHead_end s
    have hi := List.mem_range.mp within
    unfold Shape.inputHeadStart at room
    omega
  have ready (group : List (Nat × Nat)) (hg : group ∈ s.observePairs) (pin : Nat × Nat) (hp : pin ∈ group) :
      pin.1 < s.ports.length ∧ pin.2 < s.ports.length := by
    rcases List.mem_append.mp hg with input | work
    · exact inputPairs_bounded s group input pin hp
    · obtain ⟨t,inTapes,found⟩ := List.mem_flatMap.mp work
      exact workPairs_bounded s t (List.mem_range.mp inTapes) group found pin hp
  have obs := maskedReadMany_correct s.ports s.observePairs bits width ready
  have starts : observe.inputWidth = s.ports.length := rfl
  have both := parallel_correct state observe bits (wireProjection_valid _ _ stateReady) obs.1 starts.symm width
  refine ⟨both.1,?_⟩
  change (state.parallel observe).eval bits = _
  rw [both.2, wireProjection_eval _ _ _ width, obs.2]
  rfl

ptime_compile observationCircuit

end TFNP.MachineWindow
