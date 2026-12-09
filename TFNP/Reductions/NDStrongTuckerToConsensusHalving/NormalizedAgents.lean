import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Geometry

/-! # Checking the normalized valuation of each construction agent -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

def GateInput.Fits (layout : Layout) (gate : Nat) : GateInput → Prop
  | .sample row column => row < layout.dimensions ∧ column < layout.rowLength
  | .earlierGate index => index < gate

def SimulatedGate.Fits (layout : Layout) (index : Nat) : SimulatedGate → Prop
  | .invert arg => arg.Fits layout index
  | .nand left right => left.Fits layout index ∧ right.Fits layout index

theorem Layout.inputOf_lt {layout : Layout} {copy gate : Nat} (copyFits : copy < layout.copies)
    (gateFits : gate < layout.gates) {port : GateInput} (valid : port.Fits layout gate) :
    layout.inputOf copy port < layout.length := by
  cases port with
  | sample row column =>
    exact (layout.inputPosition_lt copyFits valid.1 valid.2).trans_le (Nat.le_add_right ..)
  | earlierGate index =>
    have earlier : index < gate := valid
    have upper := (layout.gatePosition_fits copyFits (earlier.trans gateFits)).2
    change layout.gatePosition copy index + 1 < layout.length
    omega

private theorem normalized {agent : Agent} (blocks : agent.all Block.valid = true)
    (unit : (agent.map fun b => (b.valueOn Rational.zero Rational.one).toRat).sum = 1) :
    agentValid agent = true := by
  have one : Rational.one.toRat = 1 := by decide
  let total := valueOn agent Rational.zero Rational.one
  have denominator := valueOn_pos agent blocks (by decide : 0 < Rational.zero.denominator)
    (by decide : 0 < Rational.one.denominator)
  have exactMass : total.toRat = 1 := by
    rw [valueOn_sum_blocks agent blocks (by decide) (by decide) (by rw [Rational.toRat_zero, one]; norm_num), unit]
  have scale : (0 : Rat) < total.denominator := by exact_mod_cast denominator
  rw [Rational.toRat_eq_div, div_eq_iff (ne_of_gt scale), one_mul] at exactMass
  have mass : total.numerator = Int.ofNat total.denominator := by exact_mod_cast exactMass
  simp [agentValid, blocks, ← show total = valueOn agent Rational.zero Rational.one from rfl, mass]

theorem Layout.gateAgent_valid {layout : Layout} {copy index : Nat} {gate : SimulatedGate}
    (copyFits : copy < layout.copies) (gateFits : index < layout.gates) (inputs : gate.Fits layout index) :
    agentValid (layout.gateAgent copy index gate) = true := by
  let start := layout.gatePosition copy index
  have upper := (layout.gatePosition_fits copyFits gateFits).2
  have first : start < layout.length := by dsimp [start]; omega
  have third : start + 2 < layout.length := by dsimp [start]; omega
  cases gate with
  | invert input =>
    have port := layout.inputOf_lt copyFits gateFits inputs
    apply normalized
    · simp [Layout.gateAgent, ← show start = layout.gatePosition copy index from rfl,
        layout.unitBlock_valid first (by decide : 0 < 3), layout.unitBlock_valid third (by decide : 0 < 3),
        layout.unitBlock_valid port (by decide : 0 < 3)]
    · norm_num [Layout.gateAgent, ← show start = layout.gatePosition copy index from rfl,
        layout.unitBlock_mass first (by decide : 0 < 3), layout.unitBlock_mass third (by decide : 0 < 3),
        layout.unitBlock_mass port (by decide : 0 < 3)]
  | nand left right =>
    have portLeft := layout.inputOf_lt copyFits gateFits inputs.1
    have portRight := layout.inputOf_lt copyFits gateFits inputs.2
    apply normalized
    · simp [Layout.gateAgent, ← show start = layout.gatePosition copy index from rfl,
        layout.unitBlock_valid first (by decide : 0 < 5), layout.unitBlock_valid third (by decide : 0 < 5),
        layout.unitBlock_valid portLeft (by decide : 0 < 5), layout.unitBlock_valid portRight (by decide : 0 < 5)]
    · norm_num [Layout.gateAgent, ← show start = layout.gatePosition copy index from rfl,
        layout.unitBlock_mass first (by decide : 0 < 5), layout.unitBlock_mass third (by decide : 0 < 5),
        layout.unitBlock_mass portLeft (by decide : 0 < 5), layout.unitBlock_mass portRight (by decide : 0 < 5)]

theorem Layout.auxiliaryAgent_valid {layout : Layout} {copy index : Nat}
    (copyFits : copy < layout.copies) (gateFits : index < layout.gates) :
    agentValid (layout.auxiliaryAgent copy index) = true := by
  have endBound := (layout.gatePosition_fits copyFits gateFits).2
  have inside : layout.gatePosition copy index + 3 < layout.length := by omega
  apply normalized
  · simp [Layout.auxiliaryAgent, layout.unitBlock_valid inside (by decide : 0 < 1)]
  · norm_num [Layout.auxiliaryAgent, layout.unitBlock_mass inside (by decide : 0 < 1)]

theorem Layout.feedbackAgent_valid {layout : Layout} {output : Nat}
    (positive : 0 < layout.copies) (gateFits : output < layout.gates) : agentValid (layout.feedbackAgent output) = true := by
  have inside (copy : Nat) (good : copy < layout.copies) : layout.gatePosition copy output + 1 < layout.length := by
    have endBound := (layout.gatePosition_fits good gateFits).2
    omega
  apply normalized
  · simp only [Layout.feedbackAgent, List.all_eq_true, List.mem_map, List.mem_range]
    rintro _ ⟨copy, bound, rfl⟩
    exact layout.unitBlock_valid (inside copy bound) positive
  · simp only [Layout.feedbackAgent, List.map_map]
    have map : (List.range layout.copies).map
          (fun copy => ((layout.unitBlock (layout.gatePosition copy output + 1) 1 layout.copies).valueOn
              Rational.zero Rational.one).toRat) =
        List.replicate layout.copies (1 / (layout.copies : Rat)) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      simp only [List.mem_map]
      rintro _ ⟨copy, mem, rfl⟩
      simpa using layout.unitBlock_mass (numerator := 1) (inside copy (List.mem_range.mp mem)) positive
    simp only [Function.comp_def]
    rw [map, List.sum_replicate]
    have nzero : (layout.copies : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
    simp [nsmul_eq_mul, nzero]

theorem constructionAgents_valid {dimensions : Nat} {gates : List SimulatedGate} {outputs : List Nat}
    (positive : 0 < dimensions)
    (ready : ∀ gate index, (gate, index) ∈ gates.zipIdx → gate.Fits ⟨dimensions, gates.length⟩ index)
    (outputFits : ∀ output ∈ outputs, output < gates.length) :
    (constructionAgents dimensions gates outputs).all agentValid = true := by
  let layout : Layout := ⟨dimensions, gates.length⟩
  have copies : 0 < layout.copies := by simp [layout, Layout.copies, positive]
  apply List.all_eq_true.mpr
  intro agent member
  simp only [constructionAgents, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_map, Prod.exists] at member
  rcases member with reg | ⟨output, outputMem, eq⟩
  · obtain ⟨copy, copyFits, gate, index, gateMem, eq⟩ := reg
    have indexFits : index < gates.length := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp gateMem)).1
    rcases eq with eq | eq
    · rw [eq]
      exact Layout.gateAgent_valid copyFits indexFits (ready gate index gateMem)
    · rw [eq]
      exact Layout.auxiliaryAgent_valid copyFits indexFits
  · rw [← eq]
    exact Layout.feedbackAgent_valid copies (outputFits output outputMem)

end TFNP.NDStrongTucker
