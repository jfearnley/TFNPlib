import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MedianEvaluation
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeValue

/-! # Evaluate a sector by taking the median of its five probes -/

namespace TFNP.QuadraticKKT.Backpropagation

open StaircaseSmoothing Mesa BooleanCircuit

noncomputable def sectorProbeSchedule (o : MesaOracle) (base : Nat) : List (ScheduledBlock Nat) × Nat :=
  scheduleBlocks (probeBlock o (mesaOracleCircuit o).assembleNandNetlist) (List.range 5) base

theorem sectorProbeSchedule_length (o : MesaOracle) (base : Nat) :
    (sectorProbeSchedule o base).1.length = 5 := by
  unfold sectorProbeSchedule
  rw [scheduleBlocks_length,List.length_range]

noncomputable def sectorProbe (o : MesaOracle) (base : Nat) (j : Probe) : ScheduledBlock Nat :=
  (sectorProbeSchedule o base).1[j.val]'(by rw [sectorProbeSchedule_length]; exact j.isLt)

theorem sectorProbe_item (o : MesaOracle) (base : Nat) (j : Probe) :
    (sectorProbe o base j).item = j.val := by
  have items := scheduleBlocks_items (probeBlock o (mesaOracleCircuit o).assembleNandNetlist) (List.range 5) base
  change (sectorProbeSchedule o base).1.map ScheduledBlock.item = _ at items
  have h := congrArg (fun xs : List Nat => xs[j.val]?) items
  have jLeft : j.val < (sectorProbeSchedule o base).1.length := by rw [sectorProbeSchedule_length]; exact j.isLt
  have jRight : j.val < (List.range 5).length := by simp only [List.length_range]; exact j.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem jLeft,List.getElem?_eq_getElem jRight,List.getElem_range,
    Option.map_some,Option.some.injEq] at h
  exact h

noncomputable def sectorProbeValue (o : MesaOracle) (base : Nat) (v : Nat → Rat) (j : Probe) : Rat :=
  v (sectorProbe o base j).block.output

noncomputable def sectorMedianOffset (o : MesaOracle) (base : Nat) (offset : Nat → Rat) : ProbeTriple → Probe → Rat :=
  medianOffsets offset (sectorProbeSchedule o base).2

theorem sectorProbeBlock_ready (o : MesaOracle) (base : Nat) (large : 4 < base) (positive : 0 < o.addressWidth.length)
    (probe : Nat) :
    BlockReady base (probeBlock o (mesaOracleCircuit o).assembleNandNetlist probe base) := by
  let c := mesaOracleCircuit o
  have ⟨valid,width,_⟩ := mesaOracleCircuit_lookupReady o
  have cPos : 0 < c.inputWidth := by
    change 0 < (mesaOracleCircuit o).inputWidth
    rw [width,MesaOracle.axes,List.length_append]
    omega
  obtain ⟨topology,scope⟩ := toNandNetlist_topological c cPos valid
  have nw : c.assembleNandNetlist.inputs.length = o.axes.length := by
    simpa only [assembleNandNetlist_eq,show c.toNandNetlist.inputs.length = c.inputWidth from rfl] using width
  exact probeBlock_ready o c.assembleNandNetlist probe base large nw
    (by simpa only [assembleNandNetlist_eq,show c.toNandNetlist.inputs.length = c.inputWidth from rfl] using topology)
    (by simpa only [assembleNandNetlist_eq,show c.toNandNetlist.inputs.length = c.inputWidth from rfl] using scope)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem sectorProbe_steps (o : MesaOracle) (base : Nat) (v offset : Nat → Rat)
    (large : 4 < base) (positive : 0 < o.addressWidth.length)
    (steps : GateEquations v offset base (parityBlock o (mesaOracleCircuit o) base).gates) :
    let plan := sectorProbeSchedule o base
    let wires := plan.1.map (fun item => item.block.output)
    (parityBlock o (mesaOracleCircuit o) base).output = (probeMedianBlock plan.2 wires).output ∧
      GateEquations v offset plan.2 (probeMedianBlock plan.2 wires).gates ∧
      (∀ j : Probe, 4 < (sectorProbe o base j).start ∧
        GateEquations v offset (sectorProbe o base j).start
          (probeBlock o (mesaOracleCircuit o).assembleNandNetlist j.val (sectorProbe o base j).start).gates ∧
        sectorProbeValue o base v j =
          v (probeBlock o (mesaOracleCircuit o).assembleNandNetlist j.val (sectorProbe o base j).start).output) ∧
      0 < plan.2 ∧ ∀ w ∈ wires, w < plan.2 := by
  let build := probeBlock o (mesaOracleCircuit o).assembleNandNetlist
  let plan := sectorProbeSchedule o base
  let gates := plan.1.flatMap (fun s => s.block.gates)
  let wires := plan.1.map (fun s => s.block.output)
  let median := probeMedianBlock plan.2 wires
  have fold := scheduleBlocks_fold build (List.range 5) ([],base,[])
  have assembled : (List.range 5).foldl (fun state j =>
      let part := build j state.2.1
      (state.1++part.gates,part.next,state.2.2++[part.output])) ([],base,[]) = (gates,plan.2,wires) := fold
  have shape : parityBlock o (mesaOracleCircuit o) base = ⟨gates++median.gates,median.next,median.output⟩ := by
    unfold parityBlock
    change (let body := (List.range 5).foldl (fun state j =>
      let part := build j state.2.1
      (state.1++part.gates,part.next,state.2.2++[part.output])) ([],base,[])
      let finish := probeMedianBlock body.2.1 body.2.2
      (⟨body.1++finish.gates,finish.next,finish.output⟩ : ClippedBlock)) = _
    rw [assembled]
  rw [shape] at steps
  obtain ⟨head,finish⟩ := steps.split
  have ready (j : Nat) (_ : j ∈ List.range 5) (start : Nat) (later : base ≤ start) :
      BlockReady start (build j start) :=
    sectorProbeBlock_ready o start (large.trans_le later) positive j
  have endEq : plan.2 = base+gates.length := scheduleBlocks_next build (List.range 5) base ready
  change GateEquations v offset (base+gates.length) median.gates at finish
  rw [← endEq] at finish
  have equations := scheduleBlocks_equations build (List.range 5) base v offset ready head
  have entries := scheduleBlocks_entry build (List.range 5) base ready
  refine ⟨by rw [shape],finish,?_,by rw [endEq]; omega,?_⟩
  · intro j
    let part := sectorProbe o base j
    have member : part ∈ plan.1 := List.getElem_mem _
    have ⟨later,block,_⟩ := entries part member
    have name : part.item = j.val := sectorProbe_item o base j
    have localLaw := equations part member
    rw [block,name] at localLaw
    exact ⟨large.trans_le later,localLaw,by change v part.block.output = _; rw [block,name]⟩
  · intro w mem
    obtain ⟨part,present,rfl⟩ := List.mem_map.mp mem
    exact (entries part present).2.2

theorem sectorValue_as_median (o : MesaOracle) (base : Nat) (v offset : Nat → Rat) (noise : Rat)
    (large : 4 < base) (positive : 0 < o.addressWidth.length) (small : noise ≤ 1/1024)
    (bounded : ∀ j, |offset j| ≤ noise)
    (steps : GateEquations v offset base (parityBlock o (mesaOracleCircuit o) base).gates) :
    v (parityBlock o (mesaOracleCircuit o) base).output =
      probeMedian (sectorProbeValue o base v) (sectorMedianOffset o base offset) := by
  let plan := sectorProbeSchedule o base
  let wires := plan.1.map (fun item => item.block.output)
  obtain ⟨out,median,probes,basePos,earlier⟩ := sectorProbe_steps o base v offset large positive steps
  have read (j : Probe) : v (wires[j.val]?.getD 0) = sectorProbeValue o base v j := by
    have fit : j.val < plan.1.length := by rw [sectorProbeSchedule_length]; exact j.isLt
    have fit' : j.val < wires.length := by simpa only [wires,List.length_map] using fit
    rw [List.getElem?_eq_getElem fit',Option.getD_some]
    simp only [wires,List.getElem_map,sectorProbeValue,sectorProbe,plan]
  have range (j : Probe) : 1/4-noise ≤ v (wires[j.val]?.getD 0) ∧ v (wires[j.val]?.getD 0) ≤ 3/4+noise := by
    obtain ⟨jLarge,law,value⟩ := probes j
    rw [read,value]
    exact probeValue_bounds o (sectorProbe o base j).start j.val v offset noise jLarge positive
      (by linarith only [small]) bounded law
  have exactValue := probeMedianBlock_exact wires plan.2 v offset noise basePos earlier range bounded small median
  change v (parityBlock o (mesaOracleCircuit o) base).output =
    probeMedian (sectorProbeValue o base v) (medianOffsets offset plan.2)
  rw [out,exactValue]
  rw [show (fun p : Probe => v (wires[p.val]?.getD 0)) = sectorProbeValue o base v from funext read]

end TFNP.QuadraticKKT.Backpropagation
