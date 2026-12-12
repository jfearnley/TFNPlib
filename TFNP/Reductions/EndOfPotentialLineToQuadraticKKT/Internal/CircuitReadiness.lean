import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BlockReadiness
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleScaleBounds
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeInputEvaluation

/-! # Wire-order correctness for the assembled mesa circuit -/

namespace TFNP.QuadraticKKT.Backpropagation

open StaircaseSmoothing BooleanCircuit LinearFixpoint

private theorem lookupEarlier (values : List Nat) (base j : Nat) (positive : 0 < base)
    (earlier : ∀ v ∈ values, v < base) : values[j]?.getD 0 < base := by
  by_cases fit : j < values.length
  · simpa only [List.getElem?_eq_getElem fit,Option.getD_some] using earlier values[j] (List.getElem_mem fit)
  · simpa only [List.getElem?_eq_none (le_of_not_gt fit),Option.getD_none] using positive

private theorem headEarlier (values : List Nat) (base : Nat) (positive : 0 < base)
    (earlier : ∀ v ∈ values, v < base) : values.headD 0 < base := by
  cases values with
  | nil => exact positive
  | cons head rest => exact earlier head List.mem_cons_self

theorem addressGates_length (gain bias : Rational) (slots : List Unit) (input base : Nat) :
    (addressGates gain bias slots input base).length = 2*slots.length := by
  induction slots generalizing input base with
  | nil => rfl
  | cons u rest ih =>
    simp only [addressGates,List.length_cons,ih]
    omega

theorem addressGates_ready (gain bias : Rational) (slots : List Unit) (input base : Nat)
    (inputEarlier : input < base) (gainDen : 0 < gain.denominator) (biasDen : 0 < bias.denominator) :
    CircuitReady base (addressGates gain bias slots input base) := by
  induction slots generalizing input base with
  | nil => trivial
  | cons u rest ih =>
    have one : 0 < (1 : Nat) := Nat.zero_lt_one
    exact ⟨⟨inputEarlier,Nat.zero_lt_of_lt inputEarlier,gainDen,one,biasDen⟩,
      ⟨inputEarlier.trans (Nat.lt_succ_self _),Nat.lt_succ_self _,one,one,one⟩,ih (base+1) (base+2) (by omega)⟩

theorem probeAddressGates_length (input base count : Nat) (parity : Bool) (probe : Nat) (slots : List Unit) :
    (probeAddressGates input base count parity probe slots).length = 2+2*slots.length := by
  simp only [probeAddressGates,List.length_append,addressGates_length]
  rfl

theorem probeAddressGates_ready (input base count : Nat) (parity : Bool) (probe : Nat) (slots : List Unit)
    (earlier : input < base) (countPos : 0 < count) :
    CircuitReady base (probeAddressGates input base count parity probe slots) :=
  (probeInputGates_ready input base count parity probe earlier countPos).append
    (addressGates_ready _ _ slots (base+1) (base+2) (by omega) Nat.zero_lt_one (by norm_num))

theorem probeAddressWires_length (slots : List Unit) (base : Nat) :
    (probeAddressWires slots base).length = slots.length := by
  simp only [probeAddressWires,addressWires,List.length_map,List.length_range']

theorem probeAddressWires_earlier (slots : List Unit) (base j : Nat)
    (member : j ∈ probeAddressWires slots base) :
    j < base+(2+2*slots.length) := by
  obtain ⟨k,mem,rfl⟩ := List.mem_map.mp member
  have fit := List.mem_range'.mp mem
  omega

private theorem evaluateMesaBlock_ready (o : MesaOracle) (base : Nat) (operands : Nat × Nat × Nat)
    (wires : List Nat) (axisEarlier : 1 < base)
    (operandsEarlier : operands.1 < base ∧ operands.2.1 < base ∧ operands.2.2 < base)
    (wiresEarlier : ∀ w ∈ wires, w < base) :
    BlockReady base (evaluateMesaBlock o base operands wires) := by
  let width := o.coefficientWidth.length
  let planes := planeBank base operands width wires
  have ⟨planesReady,next,outputs⟩ : CircuitReady base planes.1 ∧ planes.2.1 = base+planes.1.length ∧
      ∀ j ∈ planes.2.2, j < planes.2.1 := by
    exact foldBlocks_ready (fun field start => planeBlock start operands width (wires.drop (3*width*field)))
      (List.range 5) base ([],base,[]) trivial (by simp) (by simp) (fun field _ start le =>
        planeBlock_ready start operands width _ ⟨operandsEarlier.1.trans_le le,operandsEarlier.2.1.trans_le le,
          operandsEarlier.2.2.trans_le le⟩ (axisEarlier.trans_le le)
          (fun w mem => (wiresEarlier w (List.mem_of_mem_drop mem)).trans_le le))
  let choose := minBlock planes.2.1 (planes.2.2.headD 0) (planes.2.2.drop 1)
  have startPos : 0 < planes.2.1 := by omega
  have compare : BlockReady planes.2.1 choose :=
    compareBlock_valid false planes.2.1 (planes.2.2.headD 0) (planes.2.2.drop 1)
      (headEarlier _ _ startPos outputs) (fun j mem => outputs j (List.mem_of_mem_drop mem))
  let capacity := powerFor (2,o.coefficientWidth)
  let clamp := scaleGate choose.output ⟨4*(capacity : Int),o.scale.precision⟩ ⟨-2*(capacity : Int),o.scale.precision⟩
  let buffered := scaleGate choose.next ⟨1,2⟩ ⟨1,4⟩
  have positive := mesaScale_precision_pos o
  have finish : CircuitReady choose.next [clamp,buffered] := by
    exact ⟨scaleGate_validAt _ _ _ _ compare.output positive positive,
      scaleGate_validAt _ _ _ _ (Nat.lt_succ_self _) (by decide) (by decide),trivial⟩
  have tailReady : CircuitReady planes.2.1 (choose.gates++[clamp,buffered]) :=
    compare.gates.append (compare.next ▸ finish)
  refine ⟨?_,?_,?_⟩
  · change CircuitReady base (planes.1++choose.gates++[clamp,buffered])
    rw [List.append_assoc]
    exact planesReady.append (next ▸ tailReady)
  · change choose.next+2 = base+(planes.1++choose.gates++[clamp,buffered]).length
    simp only [List.length_append,List.length_cons,List.length_nil]
    have j := compare.next
    omega
  · exact Nat.lt_succ_self _

private theorem probeBlock_ready (o : MesaOracle) (net : NandNetlist) (probe base : Nat) (baseLarge : 4 < base)
    (width : net.inputs.length = o.axes.length) (topology : NandGate.topological net.inputs.length net.gates)
    (netOutputs : ∀ w ∈ net.outputs, w.inScope net.inputs.length net.gates.length) :
    BlockReady base (probeBlock o net probe base) := by
  let count := powerFor (2,o.addressWidth)
  let x := probeAddressGates 0 base count o.xOdd probe o.addressWidth
  let yBase := base+x.length
  let y := probeAddressGates 1 yBase count o.yOdd probe o.addressWidth
  let inputs := probeAddressWires o.addressWidth base ++ probeAddressWires o.addressWidth yBase
  let start := yBase+y.length
  let boolean := net.gates.map (embedNandGate inputs start)
  let outputStart := start+boolean.length
  have countPos : 0 < count := by dsimp only [count]; rw [powerFor_eq]; positivity
  have xReady : CircuitReady base x := probeAddressGates_ready _ _ _ _ _ _ (by omega) countPos
  have yReady : CircuitReady yBase y := probeAddressGates_ready _ _ _ _ _ _ (by dsimp only [yBase]; omega) countPos
  have xLen : x.length = 2+2*o.addressWidth.length := probeAddressGates_length ..
  have yLen : y.length = 2+2*o.addressWidth.length := probeAddressGates_length ..
  have inputsWidth : inputs.length = net.inputs.length := by
    rw [width]
    simp only [inputs,MesaOracle.axes,List.length_append,probeAddressWires_length]
  have inputsOrder : ∀ j ∈ inputs, j < start := by
    intro j member
    rcases List.mem_append.mp member with left | right
    · have bound := probeAddressWires_earlier _ _ _ left
      dsimp only [start,yBase]
      omega
    · have bound := probeAddressWires_earlier _ _ _ right
      dsimp only [start]
      omega
  have startLarge : 4 < start := by dsimp only [start,yBase]; omega
  have boolReady : CircuitReady start boolean := by
    rw [show start = start+0 from rfl]
    exact embedNandGates_ready inputs start (by omega) inputsOrder _ 0
      (nandReady_of_topological _ _ (inputsWidth.symm ▸ topology))
  let ports := net.outputs.map (nandWireAddress inputs start)
  have outputsOrder : ∀ i ∈ ports, i < outputStart := by
    intro i member
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp member
    have scope := netOutputs w mem
    cases w with
    | input j => exact (lookupEarlier inputs start j (by omega) inputsOrder).trans_le (Nat.le_add_right ..)
    | gate j =>
      change j < net.gates.length at scope
      simpa only [outputStart,boolean,List.length_map,nandWireAddress] using Nat.add_lt_add_left scope start
  let planes := evaluateMesaBlock o outputStart (4,2,3) ports
  have planesReady : BlockReady outputStart planes :=
    evaluateMesaBlock_ready o outputStart _ _ (by dsimp only [outputStart]; omega)
      ⟨by dsimp only [outputStart]; omega,by dsimp only [outputStart]; omega,by dsimp only [outputStart]; omega⟩ outputsOrder
  have assembled : CircuitReady base (x++y++boolean) := by
    have h := xReady.append yReady
    apply h.append
    simpa only [List.length_append,start,yBase,Nat.add_assoc] using boolReady
  refine ⟨?_,?_,planesReady.output⟩
  · have later : CircuitReady (base+(x++y++boolean).length) planes.gates := by
      simpa only [outputStart,start,yBase,List.length_append,Nat.add_assoc] using planesReady.gates
    exact assembled.append later
  · have last := planesReady.next
    simpa only [probeBlock,planes,outputStart,start,yBase,x,y,boolean,ports,List.length_append,Nat.add_assoc] using last

private theorem probeMedianBlock_ready (base : Nat) (outputs : List Nat) (positive : 0 < base)
    (earlier : ∀ j ∈ outputs, j < base) : BlockReady base (probeMedianBlock base outputs) := by
  let build := fun (t : Nat × Nat × Nat) start =>
    minBlock start (outputs[t.1]?.getD 0) [outputs[t.2.1]?.getD 0,outputs[t.2.2]?.getD 0]
  let branch := triples.foldl (fun state t =>
    let b := build t state.2.1
    (state.1++b.gates,b.next,state.2.2++[b.output])) ([],base,[])
  have ⟨body,next,addresses⟩ : CircuitReady base branch.1 ∧ branch.2.1 = base+branch.1.length ∧
      ∀ j ∈ branch.2.2, j < branch.2.1 :=
    foldBlocks_ready build triples base ([],base,[]) trivial (by simp) (by simp) (fun t _ start le =>
      compareBlock_valid false start (outputs[t.1]?.getD 0) [outputs[t.2.1]?.getD 0,outputs[t.2.2]?.getD 0]
        ((lookupEarlier outputs base t.1 positive earlier).trans_le le) (by
        intro j mem
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl
        · exact (lookupEarlier outputs base t.2.1 positive earlier).trans_le le
        · exact (lookupEarlier outputs base t.2.2 positive earlier).trans_le le))
  let choose := maxBlock branch.2.1 (branch.2.2.headD 0) (branch.2.2.drop 1)
  have valid : BlockReady branch.2.1 choose :=
    compareBlock_valid true branch.2.1 (branch.2.2.headD 0) (branch.2.2.drop 1)
      (headEarlier _ _ (by rw [next]; omega) addresses) (fun j mem => addresses j (List.mem_of_mem_drop mem))
  refine ⟨body.append (next ▸ valid.gates),?_,valid.output⟩
  change choose.next = base+(branch.1++choose.gates).length
  rw [List.length_append,valid.next,next,Nat.add_assoc]

section

attribute [local irreducible] probeBlock probeMedianBlock

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem parityBlock_ready (o : MesaOracle) (c : BooleanCircuit) (base : Nat) (large : 4 < base)
    (valid : c.valid = true) (width : c.inputWidth = o.axes.length) (positive : 0 < c.inputWidth) :
    BlockReady base (parityBlock o c base) := by
  let net := c.assembleNandNetlist
  obtain ⟨topology,outputs⟩ : NandGate.topological net.inputs.length net.gates ∧
      (∀ w ∈ net.outputs, w.inScope net.inputs.length net.gates.length) := by
    simpa only [net,assembleNandNetlist_eq,show c.toNandNetlist.inputs.length = c.inputWidth from rfl] using
      toNandNetlist_topological c positive valid
  have netWidth : net.inputs.length = o.axes.length := by
    simpa only [net,assembleNandNetlist_eq,show c.toNandNetlist.inputs.length = c.inputWidth from rfl] using width
  let probes := (List.range 5).foldl (fun state probe =>
    let part := probeBlock o net probe state.2.1
    (state.1++part.gates,part.next,state.2.2++[part.output])) ([],base,[])
  have ⟨body,next,addresses⟩ : CircuitReady base probes.1 ∧ probes.2.1 = base+probes.1.length ∧
      ∀ j ∈ probes.2.2, j < probes.2.1 :=
    foldBlocks_ready (probeBlock o net) (List.range 5) base ([],base,[]) trivial (by simp) (by simp)
      (fun probe _ start le => probeBlock_ready o net probe start (large.trans_le le) netWidth topology outputs)
  let choose := probeMedianBlock probes.2.1 probes.2.2
  have finish : BlockReady probes.2.1 choose := probeMedianBlock_ready probes.2.1 probes.2.2 (by rw [next]; omega) addresses
  have extension : CircuitReady (base+probes.1.length) choose.gates := by rw [← next]; exact finish.gates
  unfold parityBlock
  change BlockReady base ⟨probes.1++choose.gates,choose.next,choose.output⟩
  refine ⟨body.append extension,?_,finish.output⟩
  change choose.next = base+(probes.1++choose.gates).length
  rw [List.length_append,finish.next,next,Nat.add_assoc]

attribute [local irreducible] parityBlock

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem assembleMesaCircuit_ready (sectors : List (MesaOracle × BooleanCircuit))
    (ready : ∀ sector ∈ sectors, sector.2.valid = true ∧ sector.2.inputWidth = sector.1.axes.length ∧
      0 < sector.2.inputWidth) :
    CircuitReady 2 (assembleMesaCircuit sectors) := by
  let operands := [scaleGate 0 ⟨1,4⟩ ⟨1,4⟩,scaleGate 1 ⟨1,4⟩ ⟨1,4⟩,constantGate ⟨1,2⟩]
  let build := fun (sector : MesaOracle × BooleanCircuit) base => parityBlock sector.1 sector.2 base
  let assembled := sectors.foldl (fun state sector =>
    let part := build sector state.2.1
    (state.1++part.gates,part.next,state.2.2++[part.output])) (operands,5,[])
  have init : CircuitReady 2 operands := by
    exact ⟨scaleGate_validAt 0 2 _ _ (by decide) (by decide) (by decide),
      scaleGate_validAt 1 3 _ _ (by decide) (by decide) (by decide),
      constantGate_validAt _ 4 (by decide) (by decide),trivial⟩
  have ⟨body,next,addresses⟩ : CircuitReady 2 assembled.1 ∧ assembled.2.1 = 2+assembled.1.length ∧
      ∀ j ∈ assembled.2.2, j < assembled.2.1 :=
    foldBlocks_ready build sectors 2 (operands,5,[]) init rfl (by simp) (fun p mem base le =>
      let h := ready p mem
      parityBlock_ready p.1 p.2 base (by change 5 ≤ base at le; omega) h.1 h.2.1 h.2.2)
  let highest := maxBlock assembled.2.1 (assembled.2.2.headD 0) (assembled.2.2.drop 1)
  have positive : 0 < assembled.2.1 := by rw [next]; omega
  have finish : BlockReady assembled.2.1 highest :=
    compareBlock_valid true assembled.2.1 (assembled.2.2.headD 0) (assembled.2.2.drop 1)
      (headEarlier _ _ positive addresses) (fun j mem => addresses j (List.mem_of_mem_drop mem))
  have lastGate : CircuitReady highest.next [scaleGate highest.output ⟨-2,1⟩ ⟨3,2⟩] :=
    ⟨scaleGate_validAt _ _ _ _ finish.output (by decide) (by decide),trivial⟩
  have tail : CircuitReady assembled.2.1 (highest.gates++[scaleGate highest.output ⟨-2,1⟩ ⟨3,2⟩]) :=
    finish.gates.append (finish.next ▸ lastGate)
  change CircuitReady 2 (assembled.1++highest.gates++[scaleGate highest.output ⟨-2,1⟩ ⟨3,2⟩])
  rw [List.append_assoc]
  exact body.append (next ▸ tail)

end

end TFNP.QuadraticKKT.Backpropagation
