import TFNP.Reductions.NDStrongTuckerToConsensusHalving.GateOrientation
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.GateSimulation

/-! # Inductive simulation of every gate in a reliable copy -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

def SimulatedGate.eval (read : GateInput → Bool) : SimulatedGate → Bool
  | .invert arg => !(read arg)
  | .nand left right => !(read left && read right)

def GateInput.read (sample : Nat → Nat → Bool) (values : Bits) : GateInput → Bool
  | .sample row column => sample row column
  | .earlierGate index => values[index]?.getD false

def simulateGates (sample : Nat → Nat → Bool) (values : Bits) : List SimulatedGate → Bits
  | [] => values
  | gate :: rest => simulateGates sample (values ++ [gate.eval (GateInput.read sample values)]) rest

def orientedBit (orientation bit : Bool) : Bool := if orientation then bit else !bit

theorem signValue_oriented (orientation bit : Bool) :
    signValue orientation * signValue (orientedBit orientation bit) = signValue bit := by
  cases orientation <;> cases bit <;> norm_num [orientedBit, signValue]

private theorem reliable_gate_eval {layout : Layout} {copy index : Nat} {gate : SimulatedGate}
    {cuts : List Rational} {epsilon : Rational} (reliable : copy ∈ layout.reliableCopies cuts)
    (fits : index < layout.gates) (gateReady : gate.Fits layout index) (denominator : 0 < epsilon.denominator)
    (small : epsilon.toRat < 1 / 5) (ordered : orderedCuts Rational.zero cuts = true)
    (found : ∀ region ∈ layout.circuitSections copy, ∃ cut ∈ layout.scaleCuts cuts, region.contains cut = true)
    (balance : balanced epsilon cuts (layout.gateAgent copy index gate) = true)
    (read : GateInput → Bool)
    (inputValues : ∀ input, input.Fits layout index →
      signedUnit (layout.inputOf copy input) (layout.scaleCuts cuts) =
        signValue (layout.signAfter (layout.gatePosition copy 0) cuts) * signValue (read input)) :
    signedUnit (layout.gatePosition copy index + 1) (layout.scaleCuts cuts) =
      signValue (layout.signAfter (layout.gatePosition copy 0) cuts) * signValue (gate.eval read) := by
  have copyFits := List.mem_range.mp (List.mem_filter.mp reliable).1
  obtain ⟨before, cut, after, places, lower, upper, parity⟩ := layout.reliable_gateCut reliable fits ordered found
  have values (input : GateInput) (ready : input.Fits layout index) :
      signedUnit (layout.inputOf copy input) (layout.scaleCuts cuts) =
        signValue (before.length % 2 == 0) * signValue (read input) := by
    rw [parity]
    exact inputValues input ready
  cases gate with
  | invert arg =>
    simpa only [parity, SimulatedGate.eval] using layout.not_gate_simulates copyFits fits gateReady denominator
      (by linarith) ordered balance places lower upper (read arg) (values arg gateReady)
  | nand left right =>
    simpa only [parity, SimulatedGate.eval] using layout.nand_gate_simulates copyFits fits gateReady.1 gateReady.2 denominator
      small ordered balance places lower upper (read left) (read right) (values left gateReady.1) (values right gateReady.2)

def Layout.copyOrientation (layout : Layout) (copy : Nat) (cuts : List Rational) : Bool :=
  layout.signAfter (layout.gatePosition copy 0) cuts

def Layout.orientedSample (layout : Layout) (copy : Nat) (cuts : List Rational) (row column : Nat) : Bool :=
  orientedBit (layout.copyOrientation copy cuts) (layout.signAfter (layout.inputPosition copy row column) cuts)

theorem Layout.simulate_reliable_copy {layout : Layout} {copy : Nat} {cuts : List Rational} {epsilon : Rational}
    (reliable : copy ∈ layout.reliableCopies cuts) (denominator : 0 < epsilon.denominator)
    (small : epsilon.toRat < 1 / 5) (ordered : orderedCuts Rational.zero cuts = true)
    (found : ∀ region ∈ layout.circuitSections copy, ∃ cut ∈ layout.scaleCuts cuts, region.contains cut = true)
    (gates : List SimulatedGate)
    (ready : ∀ gate index, (gate, index) ∈ gates.zipIdx → index < layout.gates ∧ gate.Fits layout index ∧
      balanced epsilon cuts (layout.gateAgent copy index gate) = true) :
    let values := simulateGates (layout.orientedSample copy cuts) [] gates
    ∀ index < values.length, signedUnit (layout.gatePosition copy index + 1) (layout.scaleCuts cuts) =
      signValue (layout.copyOrientation copy cuts) * signValue (values[index]?.getD false) := by
  let sign := layout.copyOrientation copy cuts
  let sample := layout.orientedSample copy cuts
  let scaled := layout.scaleCuts cuts
  have copyFits := List.mem_range.mp (List.mem_filter.mp reliable).1
  have ⟨noInputs, _, _⟩ := layout.reliableCopy_exact reliable found
  have sampleValue (row column : Nat) (rowFits : row < layout.dimensions) (colFits : column < layout.rowLength) :
      signedUnit (layout.inputPosition copy row column) scaled = signValue sign * signValue (sample row column) := by
    have sectionMem : (layout.inputPosition copy row column, layout.inputPosition copy row column + 1) ∈ layout.inputSections copy :=
      List.mem_flatMap.mpr ⟨row, List.mem_range.mpr rowFits, List.mem_map.mpr ⟨column, List.mem_range.mpr colFits, rfl⟩⟩
    have uncut (p : Rat) (h : p ∈ scaled) :
        ¬ ((layout.inputPosition copy row column : Rat) < p ∧ p < (layout.inputPosition copy row column : Rat) + 1) := by
      intro hit
      have absent := noInputs _ sectionMem p h
      have during : CutSection.contains (layout.inputPosition copy row column, layout.inputPosition copy row column + 1) p = true := by
        simp only [CutSection.contains, Bool.and_eq_true, decide_eq_true_eq, Nat.cast_add, Nat.cast_one]
        exact hit
      simp [during] at absent
    rw [layout.samplePure copyFits rowFits colFits ordered uncut]
    exact (signValue_oriented sign _).symm
  have loop (prior : Bits) (todo : List SimulatedGate)
      (bounds : ∀ gate index, (gate, index) ∈ todo.zipIdx prior.length → index < layout.gates ∧ gate.Fits layout index ∧
        balanced epsilon cuts (layout.gateAgent copy index gate) = true)
      (seen : ∀ index < prior.length, signedUnit (layout.gatePosition copy index + 1) scaled =
        signValue sign * signValue (prior[index]?.getD false)) :
      let values := simulateGates sample prior todo
      ∀ index < values.length, signedUnit (layout.gatePosition copy index + 1) scaled =
        signValue sign * signValue (values[index]?.getD false) := by
    induction todo generalizing prior with
    | nil => exact seen
    | cons gate rest ih =>
      obtain ⟨fits, scope, balance⟩ := bounds gate prior.length List.mem_cons_self
      have inputValues (port : GateInput) (available : port.Fits layout prior.length) :
          signedUnit (layout.inputOf copy port) scaled = signValue sign * signValue (port.read sample prior) := by
        cases port with
        | sample row column => exact sampleValue row column available.1 available.2
        | earlierGate other => exact seen other available
      have current := reliable_gate_eval reliable fits scope denominator small ordered found balance
        (GateInput.read sample prior) inputValues
      let bit := gate.eval (GateInput.read sample prior)
      have earlierValues (i : Nat) (within : i < (prior ++ [bit]).length) :
          signedUnit (layout.gatePosition copy i + 1) scaled = signValue sign * signValue ((prior ++ [bit])[i]?.getD false) := by
        by_cases earlier : i < prior.length
        · rw [List.getElem?_append_left earlier]
          exact seen i earlier
        · have next : i = prior.length := by
            simp only [List.length_append, List.length_cons, List.length_nil] at within
            omega
          subst i
          rw [List.getElem?_append_right le_rfl]
          simpa [bit, scaled, sign, Layout.copyOrientation] using current
      have tail (later : SimulatedGate) (idx : Nat) (mem : (later, idx) ∈ rest.zipIdx (prior ++ [bit]).length) :
          idx < layout.gates ∧ later.Fits layout idx ∧ balanced epsilon cuts (layout.gateAgent copy idx later) = true := by
        have there : (later, idx) ∈ (gate :: rest).zipIdx prior.length := by
          simp only [List.zipIdx_cons, List.mem_cons]
          exact Or.inr (by simpa using mem)
        exact bounds later idx there
      exact ih (prior ++ [bit]) tail earlierValues
  exact loop [] gates ready (by simp)

end TFNP.NDStrongTucker
