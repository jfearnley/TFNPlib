import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.NashGates
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.WellSupportedGates
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Recovery for the two graphical-game hardness reductions -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame PureCircuit

theorem build_winLose {g : Gadgets} (wins : g.WinLose) (x : RestrictedPureCircuit.Instance) :
    (build (g, x)).winLose = true := by
  unfold build Game.winLose
  apply List.all_eq_true.mpr
  intro player member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  change (if i % g.stride < g.primary.length then
      match x.circuit.gates.find? (fun gate : Gate => gate.outputs.contains (i / g.stride)) with
      | some gate => gatePlayer g (i / g.stride) gate
      | none => defaultPlayer
    else ⟨[g.slot (i / g.stride) 0], copyingTable⟩).table.winLose = true
  split
  · split
    · rename_i gate _
      cases gate with
      | nor a b o => exact (by decide : defaultPlayer.table.winLose = true)
      | not a o => exact wins.negation
      | and a b o => exact wins.conjunction
      | purify a l r =>
        simp only [gatePlayer]
        split
        · exact wins.low
        · exact wins.high
    · exact (by decide : defaultPlayer.table.winLose = true)
  · exact (by decide : copyingTable.winLose = true)

private def GateDecoded (f : Nat → Value) : Gate → Prop
  | .nor .. => False
  | .not a o => Gate.acceptsNot (f a) (f o) = true
  | .and a b o => Gate.acceptsAnd (f a) (f b) (f o) = true
  | .purify a l r => Gate.acceptsPurify (f a) (f l) (f r) = true

private theorem recover_assignment (x : RestrictedPureCircuit.Instance) (decoder : Decoder) (p : Profile)
    (valid : x.valid = true)
    (atGate : ∀ gate ∈ x.circuit.gates, GateDecoded (decode decoder p) gate) :
    RestrictedPureCircuit.IsSolution x (recover ⟨decoder, x, p⟩) := by
  let assignment := (List.range x.circuit.nodes.length).map (decode decoder p)
  have width : assignment.length = x.circuit.nodes.length := by simp [assignment]
  have read (j : Nat) (hj : j < x.circuit.nodes.length) :
      Gate.read assignment j = decode decoder p j := by
    simp only [Gate.read, assignment, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some]
  unfold recover RestrictedPureCircuit.IsSolution
  simp only [valid, ↓reduceIte, RestrictedPureCircuit.check, Bool.and_eq_true, beq_iff_eq, true_and]
  refine ⟨width, List.all_eq_true.mpr (fun gate member => ?_)⟩
  have everyWire : ∀ j ∈ gate.inputs ++ gate.outputs, j < x.circuit.nodes.length :=
    fun j hj => of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (source_gate_valid valid member).1).1 j hj)
  have exactRead (j : Nat) (hj : j ∈ gate.inputs ++ gate.outputs) := read j (everyWire j hj)
  have accepted := atGate gate member
  change Gate.accepts assignment gate = true
  cases gate with
  | nor a b o => exact False.elim accepted
  | not a o =>
    simp only [GateDecoded] at accepted
    simpa only [Gate.accepts, exactRead a (by simp [Gate.inputs, Gate.outputs]),
      exactRead o (by simp [Gate.inputs, Gate.outputs])] using accepted
  | and a b o =>
    simp only [GateDecoded] at accepted
    simpa only [Gate.accepts, exactRead a (by simp [Gate.inputs, Gate.outputs]),
      exactRead b (by simp [Gate.inputs, Gate.outputs]),
      exactRead o (by simp [Gate.inputs, Gate.outputs])] using accepted
  | purify a l r =>
    simp only [GateDecoded] at accepted
    simpa only [Gate.accepts, exactRead a (by simp [Gate.inputs, Gate.outputs]),
      exactRead l (by simp [Gate.inputs, Gate.outputs]),
      exactRead r (by simp [Gate.inputs, Gate.outputs])] using accepted

theorem recover_wsne (ε : Rational) (positive : 0 < ε.denominator) (copies : Nat) (pos : 0 < copies)
    (enough : ε.toRat + 2 * (1 / 2 : Rat)^copies < 1)
    (x : RestrictedPureCircuit.Instance) (p : Profile)
    (accepted : check .wellSupported ε (build (wsneGadgets copies, x)) p = true) :
    RestrictedPureCircuit.IsSolution x (recover ⟨wsneDecoder copies, x, p⟩) := by
  cases valid : x.valid
  · simp [recover, RestrictedPureCircuit.IsSolution, RestrictedPureCircuit.check, valid]
  · have solution := (check_iff positive (build_valid (wsneGadgets_valid copies pos) valid)).mp accepted
    have h : WellSupportedWitness copies x ε.toRat p :=
      ⟨pos, enough, valid, (Bool.and_eq_true_iff.mp solution.1.1).2, solution.2⟩
    apply recover_assignment x (wsneDecoder copies) p valid
    intro gate member
    have correct := wsne_gate_correct h gate member
    cases gate <;> exact correct

theorem recover_nash (ε : Rational) (positive : 0 < ε.denominator) (width : Nat) (pos : 0 < width)
    (δ : Rat) (marginPos : 0 < δ) (small : δ ≤ 1 / 6) (epsilon : ε.toRat = 1 / 2 - 3 * δ)
    (enough : 2 ≤ (width : Rat) * δ^3)
    (x : RestrictedPureCircuit.Instance) (p : Profile)
    (accepted : check .nash ε (build (nashGadgets width δ, x)) p = true) :
    RestrictedPureCircuit.IsSolution x (recover ⟨nashDecoder width δ, x, p⟩) := by
  cases valid : x.valid
  · simp [recover, RestrictedPureCircuit.IsSolution, RestrictedPureCircuit.check, valid]
  · have solution := (check_iff positive (build_valid (nashGadgets_valid width δ pos) valid)).mp accepted
    have h : NashWitness width δ x p :=
      ⟨pos, marginPos, small, enough, valid, (Bool.and_eq_true_iff.mp solution.1.1).2,
        epsilon ▸ solution.2⟩
    apply recover_assignment x (nashDecoder width δ) p valid
    intro gate member
    have correct := nash_gate_correct h gate member
    cases gate <;> exact correct

theorem exists_copies (ε : Rat) (nonneg : 0 ≤ ε) (small : ε < 1) :
    ∃ d : Nat, 0 < d ∧ ε + 2 * (1 / 2 : Rat)^d < 1 := by
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (show 0 < (1 - ε) / 2 by linarith)
    (by norm_num : (1 / 2 : Rat) < 1)
  refine ⟨d, ?_, by linarith⟩
  by_contra! zero
  have eq : d = 0 := by omega
  rw [eq, pow_zero] at hd
  linarith

theorem exists_width (δ : Rat) (positive : 0 < δ) :
    ∃ width : Nat, 0 < width ∧ 2 ≤ (width : Rat) * δ^3 := by
  obtain ⟨width, hw⟩ := exists_nat_ge (max 1 (2 / δ^3))
  have enough := (le_max_right _ _).trans hw
  have one : (1 : Rat) ≤ width := (le_max_left _ _).trans hw
  exact ⟨width, by exact_mod_cast one, (div_le_iff₀ (pow_pos positive _)).mp enough⟩

end TFNP.RestrictedPureCircuitToGraphicalGame
