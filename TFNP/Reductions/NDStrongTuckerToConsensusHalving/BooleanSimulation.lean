import TFNP.Data.Circuit.NandNetlist
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.CircuitSimulation

/-! # Translating routed NAND netlists into the valuation gadgets -/

namespace TFNP.NDStrongTucker

open BooleanCircuit (Wire NandGate routeOutputs)
open ConsensusHalving

def wireInput (width : Nat) : Wire → GateInput
  | .input i => .sample (i / width) (i % width)
  | .gate i => .earlierGate i

def valuationGate (width : Nat) : NandGate → SimulatedGate
  | .invert a => .invert (wireInput width a)
  | .nand a b => .nand (wireInput width a) (wireInput width b)

def simulatedCircuit (dimensions : Nat) (circuit : BooleanCircuit) : List SimulatedGate × List Nat :=
  let net := circuit.toNandNetlist
  let routed := routeOutputs net.gates net.outputs
  (routed.1.map (valuationGate (Layout.rowLength ⟨dimensions, 0⟩)), routed.2)

def compileSimulatedCircuit (dimensions : Nat) (circuit : BooleanCircuit) : List SimulatedGate × List Nat :=
  let net := circuit.assembleNandNetlist
  let routed := BooleanCircuit.routeOutputBlocks net.gates net.outputs
  (routed.1.map (valuationGate (Layout.rowLength ⟨dimensions, 0⟩)), routed.2)

theorem compileSimulatedCircuit_eq (n : Nat) (circuit : BooleanCircuit) :
    compileSimulatedCircuit n circuit = simulatedCircuit n circuit := by
  simp only [compileSimulatedCircuit, simulatedCircuit, BooleanCircuit.assembleNandNetlist_eq, BooleanCircuit.routeOutputBlocks_eq]

private theorem Layout.rowLength_pos (layout : Layout) : 0 < layout.rowLength := by
  simp [Layout.rowLength, rowResolution_pos]

private theorem wireInput_fits {layout : Layout} {index : Nat} {wire : Wire}
    (inScope : wire.inScope (layout.dimensions * layout.rowLength) index) :
    (wireInput layout.rowLength wire).Fits layout index := by
  cases wire with
  | input i =>
    have h : i < layout.dimensions * layout.rowLength := inScope
    exact ⟨(Nat.div_lt_iff_lt_mul layout.rowLength_pos).mpr h, Nat.mod_lt i layout.rowLength_pos⟩
  | gate i => exact inScope

theorem simulatedCircuit_fits {dimensions : Nat} {circuit : BooleanCircuit}
    (positive : 0 < dimensions) (valid : circuit.valid = true)
    (width : circuit.inputWidth = dimensions * (Layout.rowLength ⟨dimensions, 0⟩)) :
    let sim := simulatedCircuit dimensions circuit
    (∀ gate index, (gate, index) ∈ sim.1.zipIdx → gate.Fits ⟨dimensions, sim.1.length⟩ index) ∧
      (∀ output ∈ sim.2, output < sim.1.length) := by
  let net := circuit.toNandNetlist
  let routed := routeOutputs net.gates net.outputs
  let w := Layout.rowLength ⟨dimensions, 0⟩
  have inputPositive : 0 < circuit.inputWidth := by
    rw [width]
    exact Nat.mul_pos positive (Layout.rowLength_pos _)
  have ⟨netValid, outputsValid⟩ := BooleanCircuit.toNandNetlist_topological circuit inputPositive valid
  have routedValid := BooleanCircuit.routeOutputs_topological net.gates net.outputs netValid outputsValid
  have outputsBound := (BooleanCircuit.routeOutputs_eval [] net circuit.toNandNetlist_outputs_ready).1
  change (∀ gate index, (gate, index) ∈ (routed.1.map (valuationGate w)).zipIdx →
    gate.Fits ⟨dimensions, (routed.1.map (valuationGate w)).length⟩ index) ∧
    (∀ output ∈ routed.2, output < (routed.1.map (valuationGate w)).length)
  refine ⟨?_, by simpa only [List.length_map] using outputsBound⟩
  intro gate index member
  rw [List.zipIdx_map] at member
  obtain ⟨⟨original, oldIndex⟩, found, eq⟩ := List.mem_map.mp member
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have scope := routedValid original oldIndex found
  rw [width] at scope
  cases original with
  | invert port => exact wireInput_fits scope
  | nand a b => exact ⟨wireInput_fits scope.1, wireInput_fits scope.2⟩

theorem simulatedCircuit_outputs (dimensions : Nat) (circuit : BooleanCircuit) :
    (simulatedCircuit dimensions circuit).2.length = circuit.outputs.length := by
  simp [simulatedCircuit, BooleanCircuit.toNandNetlist]

private theorem Layout.samples_read {layout : Layout} (copy index : Nat) (cuts : List Rational)
    (fits : index < layout.dimensions * layout.rowLength) :
    (layout.samples copy cuts)[index]? = some (layout.signAfter
      (layout.inputPosition copy (index / layout.rowLength) (index % layout.rowLength)) cuts) := by
  let row := index / layout.rowLength
  let col := index % layout.rowLength
  have rowFits : row < layout.dimensions := (Nat.div_lt_iff_lt_mul layout.rowLength_pos).mpr fits
  have colFits : col < layout.rowLength := Nat.mod_lt _ layout.rowLength_pos
  have decomposed : row * layout.rowLength + col = index :=
    (Nat.div_add_mod' index layout.rowLength)
  have cell := congrArg (fun (bits : Bits) => bits[col]?) (layout.read_sampleRow copy row cuts rowFits)
  simpa only [List.getElem?_take_of_lt colFits, List.getElem?_drop, decomposed, Layout.sampleRow,
    List.getElem?_map, List.getElem?_range colFits, Option.map_some] using cell

def Layout.orientedBits (layout : Layout) (copy : Nat) (cuts : List Rational) : Bits :=
  (layout.samples copy cuts).map (orientedBit (layout.copyOrientation copy cuts))

private theorem orientedBits_read {layout : Layout} {copy i : Nat} {cuts : List Rational}
    (fits : i < layout.dimensions * layout.rowLength) :
    (layout.orientedBits copy cuts)[i]?.getD false =
      layout.orientedSample copy cuts (i / layout.rowLength) (i % layout.rowLength) := by
  simp only [Layout.orientedBits, List.getElem?_map, layout.samples_read copy i cuts fits, Option.map_some,
    Option.getD_some, Layout.orientedSample]

private theorem evalGates_simulate {layout : Layout} {copy : Nat} {cuts : List Rational}
    (gates : List NandGate) (values : Bits)
    (ready : ∀ gate index, (gate, index) ∈ gates.zipIdx values.length →
      gate.inScope (layout.dimensions * layout.rowLength) index) :
    simulateGates (layout.orientedSample copy cuts) values (gates.map (valuationGate layout.rowLength)) =
      NandGate.evalGates (layout.orientedBits copy cuts) values gates := by
  induction gates generalizing values with
  | nil => rfl
  | cons gate rest ih =>
    have scope := ready gate values.length List.mem_cons_self
    have read (wire : Wire) (fits : wire.inScope (layout.dimensions * layout.rowLength) values.length) :
        (wireInput layout.rowLength wire).read (layout.orientedSample copy cuts) values =
          wire.read (layout.orientedBits copy cuts) values := by
      cases wire with
      | input i => exact (orientedBits_read fits).symm
      | gate i => rfl
    have step : (valuationGate layout.rowLength gate).eval (GateInput.read (layout.orientedSample copy cuts) values) =
        gate.eval (layout.orientedBits copy cuts) values := by
      cases gate with
      | invert arg => simp only [valuationGate, SimulatedGate.eval, NandGate.eval, read _ scope]
      | nand a b => simp only [valuationGate, SimulatedGate.eval, NandGate.eval, read a scope.1, read b scope.2]
    simp only [List.map_cons, simulateGates, NandGate.evalGates, step]
    apply ih
    intro later idx member
    apply ready later idx
    rw [List.zipIdx_cons]
    exact List.mem_cons_of_mem _ (by simpa using member)

theorem simulatedCircuit_eval {dimensions : Nat} {circuit : BooleanCircuit} {copy : Nat} {cuts : List Rational}
    (positive : 0 < dimensions) (valid : circuit.valid = true)
    (width : circuit.inputWidth = dimensions * (Layout.rowLength ⟨dimensions, 0⟩)) :
    let sim := simulatedCircuit dimensions circuit
    let layout : Layout := ⟨dimensions, sim.1.length⟩
    let values := simulateGates (layout.orientedSample copy cuts) [] sim.1
    sim.2.map (fun i => values[i]?.getD false) = circuit.eval (layout.orientedBits copy cuts) := by
  let net := circuit.toNandNetlist
  let routed := routeOutputs net.gates net.outputs
  let layout : Layout := ⟨dimensions, (simulatedCircuit dimensions circuit).1.length⟩
  have inputPositive : 0 < circuit.inputWidth := by
    rw [width]
    exact Nat.mul_pos positive (Layout.rowLength_pos _)
  have ⟨scope, ports⟩ := BooleanCircuit.toNandNetlist_topological circuit inputPositive valid
  have topo := BooleanCircuit.routeOutputs_topological net.gates net.outputs scope ports
  have ready (gate : NandGate) (index : Nat) (member : (gate, index) ∈ routed.1.zipIdx) :
      gate.inScope (layout.dimensions * layout.rowLength) index := by
    change gate.inScope (dimensions * (Layout.rowLength ⟨dimensions, 0⟩)) index
    rw [← width]
    exact topo gate index member
  change routed.2.map (fun i => (simulateGates (layout.orientedSample copy cuts) []
    (routed.1.map (valuationGate layout.rowLength)))[i]?.getD false) = _
  rw [evalGates_simulate routed.1 [] ready]
  exact (BooleanCircuit.routeOutputs_eval (layout.orientedBits copy cuts) net
    circuit.toNandNetlist_outputs_ready).2.trans (circuit.toNandNetlist_correct _)

end TFNP.NDStrongTucker
