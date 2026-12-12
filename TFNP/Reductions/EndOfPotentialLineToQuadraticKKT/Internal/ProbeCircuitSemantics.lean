import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.GateReplay
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.CircuitReadiness
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeAddressEvaluation
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleProbeLookup

/-! # Gate-level evaluation of a safe parity probe -/

namespace TFNP.QuadraticKKT.Backpropagation

open Mesa BooleanArithmetic BooleanCircuit MeteredSubdivision StaircaseSmoothing LinearFixpoint

def probePlaneInput (o : MesaOracle) (net : NandNetlist) (base : Nat) : Nat × List Nat :=
  let span := 2+2*o.addressWidth.length
  let start := base+span+span
  let address := probeAddressWires o.addressWidth base ++ probeAddressWires o.addressWidth (base+span)
  (start+net.gates.length,net.outputs.map (nandWireAddress address start))

theorem probePlaneInput_scope (o : MesaOracle) (base : Nat) (baseLarge : 4 < base)
    (addrPos : 0 < o.addressWidth.length) :
    let plan := probePlaneInput o (mesaOracleCircuit o).assembleNandNetlist base
    4 < plan.1 ∧ (∀ w ∈ plan.2, w < plan.1) ∧ plan.2.length = 15*o.coefficientWidth.length := by
  let c := mesaOracleCircuit o
  let net := c.assembleNandNetlist
  let span := 2+2*o.addressWidth.length
  let start := base+span+span
  let addr := probeAddressWires o.addressWidth base ++ probeAddressWires o.addressWidth (base+span)
  have ⟨valid,inputs,outs⟩ := mesaOracleCircuit_lookupReady o
  have cPositive : 0 < c.inputWidth := by
    change 0 < (mesaOracleCircuit o).inputWidth
    rw [inputs,MesaOracle.axes,List.length_append]
    omega
  have width : addr.length = c.inputWidth := by
    change addr.length = (mesaOracleCircuit o).inputWidth
    rw [inputs]
    simp only [addr,MesaOracle.axes,List.length_append,probeAddressWires_length]
  have topology : ∀ w ∈ net.outputs, w.inScope c.inputWidth net.gates.length := by
    simpa only [net,assembleNandNetlist_eq] using (toNandNetlist_topological c cPositive valid).2
  have ground : ∀ a ∈ addr, a < start := by
    intro a mem
    rcases List.mem_append.mp mem with first | second
    · have bound := probeAddressWires_earlier _ _ _ first
      dsimp only [start,span]
      omega
    · exact probeAddressWires_earlier _ _ _ second
  have outLength : net.outputs.length = c.outputWidth := by
    have h := congrArg List.length (toNandNetlist_correct c [])
    simpa only [net,assembleNandNetlist_eq,NandNetlist.eval,List.length_map,BooleanCircuit.eval_length] using h
  change 4 < start+net.gates.length ∧
    (∀ w ∈ net.outputs.map (nandWireAddress addr start), w < start+net.gates.length) ∧
    (net.outputs.map (nandWireAddress addr start)).length = 15*o.coefficientWidth.length
  refine ⟨by dsimp only [start]; omega,?_,?_⟩
  · intro j mem
    obtain ⟨w,present,rfl⟩ := List.mem_map.mp mem
    have fits := topology w present
    cases w with
    | input k =>
      have ki : k < addr.length := width ▸ fits
      rw [nandWireAddress,List.getElem?_eq_getElem ki,Option.getD_some]
      exact (ground addr[k] (List.getElem_mem ki)).trans_le (Nat.le_add_right ..)
    | gate k => exact Nat.add_lt_add_left fits start
  · rw [List.length_map,outLength]
    change (mesaOracleCircuit o).outputWidth = _
    rw [outs]
    simp only [MesaOracle.outputs,List.length_flatMap,List.map_const',List.length_replicate,List.sum_replicate,nsmul_eq_mul]
    rfl

theorem probeBlock_plane_tail (o : MesaOracle) (net : NandNetlist) (probe base : Nat)
    (v offset : Nat → Rat) (steps : GateEquations v offset base (probeBlock o net probe base).gates) :
    let path := probePlaneInput o net base
    let planes := evaluateMesaBlock o path.1 (4,2,3) path.2
    (probeBlock o net probe base).output = planes.output ∧ GateEquations v offset path.1 planes.gates := by
  let count := powerFor (2,o.addressWidth)
  let x := probeAddressGates 0 base count o.xOdd probe o.addressWidth
  let yBase := base+x.length
  let y := probeAddressGates 1 yBase count o.yOdd probe o.addressWidth
  let inputs := probeAddressWires o.addressWidth base ++ probeAddressWires o.addressWidth yBase
  let start := yBase+y.length
  let boolean := net.gates.map (embedNandGate inputs start)
  let planes := evaluateMesaBlock o (start+boolean.length) (4,2,3) (net.outputs.map (nandWireAddress inputs start))
  have xLen : x.length = 2+2*o.addressWidth.length := probeAddressGates_length ..
  have yLen : y.length = 2+2*o.addressWidth.length := probeAddressGates_length ..
  have shape : probePlaneInput o net base =
      (start+boolean.length,net.outputs.map (nandWireAddress inputs start)) := by
    simp only [probePlaneInput,start,yBase,inputs,boolean,List.length_map,xLen,yLen]
  dsimp only
  rw [shape]
  constructor
  · rfl
  · change GateEquations v offset base (x++y++boolean++planes.gates) at steps
    have planeSteps := steps.split.2
    have index : base+(x++y++boolean).length = start+boolean.length := by
      simp only [start,yBase,List.length_append,Nat.add_assoc]
    rw [index] at planeSteps
    exact planeSteps

theorem probeBlock_plane_bits (o : MesaOracle) (base : Nat) (probe : Probe) (v offset : Nat → Rat)
    (baseLarge : 4 < base) (addrPos : 0 < o.addressWidth.length) (noise : Rat)
    (nonneg : 0 ≤ noise) (noiseSmall : noise ≤ 1/2)
    (decoderNoise : 4096*(o.count : Rat)^2*noise ≤ 1) (bounded : ∀ i, |offset i| ≤ noise)
    (inside : InBox (fun i => v i.val)) (safe : o.ProbeReliable (fun i => v i.val) probe)
    (steps : GateEquations v offset base (probeBlock o (mesaOracleCircuit o).assembleNandNetlist probe.val base).gates) :
    let input := probePlaneInput o (mesaOracleCircuit o).assembleNandNetlist base
    let i := o.probeCenter (fun j => v j.val) inside probe
    let raw := o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
    input.2.map v = (GridCoordinates.encode o.coefficientWidth (raw.map fun a => (a+(o.centerOffset : Int)).toNat)).map bit := by
  let c := mesaOracleCircuit o
  let net := c.assembleNandNetlist
  let count := powerFor (2,o.addressWidth)
  let x := probeAddressGates 0 base count o.xOdd probe.val o.addressWidth
  let yBase := base+x.length
  let y := probeAddressGates 1 yBase count o.yOdd probe.val o.addressWidth
  let left := probeAddressWires o.addressWidth base
  let right := probeAddressWires o.addressWidth yBase
  let inputs := left++right
  let start := yBase+y.length
  let boolean := net.gates.map (embedNandGate inputs start)
  let ports := net.outputs.map (nandWireAddress inputs start)
  let planes := evaluateMesaBlock o (start+boolean.length) (4,2,3) ports
  let bx := gridAddress o.addressWidth.length (o.bucket (fun i => v i.val) probe 0)
  let by' := gridAddress o.addressWidth.length (o.bucket (fun i => v i.val) probe 1)
  have countEq : count = o.count := powerFor_eq ..
  have countPow : count = 2^o.addressWidth.length := countEq
  have countPos : 0 < count := countEq ▸ mesaOracle_count_pos o
  have intervalEq : 2*count-1 = o.scale.intervals := by rw [countPow,mesaScale_intervals]
  have xLen : x.length = 2+2*o.addressWidth.length := probeAddressGates_length ..
  have yLen : y.length = 2+2*o.addressWidth.length := probeAddressGates_length ..
  change GateEquations v offset base (x++y++boolean++planes.gates) at steps
  rw [List.append_assoc,List.append_assoc] at steps
  obtain ⟨xSteps,rest⟩ := steps.split
  change GateEquations v offset yBase (y++(boolean++planes.gates)) at rest
  obtain ⟨ySteps,tail⟩ := rest.split
  change GateEquations v offset start (boolean++planes.gates) at tail
  have boolSteps := tail.split.1
  have xBits : left.map v = bx.map bit := by
    have exactBits := probeAddressGates_correct o.addressWidth 0 base count countPow o.xOdd probe v noise (by omega)
      (inside 0) nonneg (by simpa only [countEq] using decoderNoise)
      (by rw [intervalEq,countEq]; exact safe 0)
      (attachOffsets offset base x) (attachOffsets_gates ..) (attachOffsets_bounded _ _ _ _ bounded)
    rw [xSteps.replay,intervalEq,countEq] at exactBits
    exact exactBits
  have yBits : right.map v = by'.map bit := by
    have yEarlier : 1 < yBase := by dsimp only [yBase]; omega
    have exactBits := probeAddressGates_correct o.addressWidth 1 yBase count countPow o.yOdd probe v noise yEarlier
      (inside 1) nonneg (by simpa only [countEq] using decoderNoise)
      (by rw [intervalEq,countEq]; exact safe 1)
      (attachOffsets offset yBase y) (attachOffsets_gates ..) (attachOffsets_bounded _ _ _ _ bounded)
    rw [ySteps.replay,intervalEq,countEq] at exactBits
    exact exactBits
  obtain ⟨valid,inputWidth,_⟩ := mesaOracleCircuit_lookupReady o
  have positive : 0 < c.inputWidth := by
    change 0 < (mesaOracleCircuit o).inputWidth
    rw [inputWidth,MesaOracle.axes,List.length_append]
    omega
  have width : inputs.length = c.inputWidth := by
    change inputs.length = (mesaOracleCircuit o).inputWidth
    rw [inputWidth]
    simp only [inputs,left,right,probeAddressWires_length,MesaOracle.axes,List.length_append]
  have earlier : ∀ i ∈ inputs, i < start := by
    intro i member
    rcases List.mem_append.mp member with leftMem | rightMem
    · have bound := probeAddressWires_earlier _ _ _ leftMem
      dsimp only [start,yBase]
      omega
    · have bound := probeAddressWires_earlier _ _ _ rightMem
      dsimp only [start]
      omega
  have addresses : inputs.map v = (bx++by').map bit := by
    simp only [inputs,List.map_append,xBits,yBits]
  have values := runBooleanNetlist_correct c valid positive inputs start (bx++by') v width earlier
    (GateEquations.readInputs addresses) (attachOffsets offset start boolean) (attachOffsets_gates ..)
    (fun gate member => (attachOffsets_bounded offset start boolean noise bounded gate member).trans noiseSmall)
  rw [boolSteps.replay] at values
  have shape : (probePlaneInput o net base).2 = ports := by
    dsimp only [probePlaneInput,ports,inputs,left,right,start,yBase]
    rw [xLen,yLen]
  change (probePlaneInput o net base).2.map v = _
  rw [shape]
  unfold ports
  rw [List.map_map]
  exact values.trans (congrArg (List.map bit) (mesaOracleCircuit_probeLookup o (fun i => v i.val) inside probe))

end TFNP.QuadraticKKT.Backpropagation
