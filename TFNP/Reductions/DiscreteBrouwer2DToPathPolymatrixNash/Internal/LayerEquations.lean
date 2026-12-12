import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateLaws
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Feedback

/-! # An equilibrium determines an exact fixed point of the register program -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar RegisterProgram Polymatrix

def GateInRange : Gate → Prop
  | .constant _ => True
  | .copy i | .scale _ i => i < 8
  | .add i j | .sub i j => i < 8 ∧ j < 8

def layerValue (profile : Profile) (j r : Nat) : Rat :=
  10 * valueAt (spine profile (variableIndex j)) r

def layerState (profile : Profile) (j : Nat) : State :=
  fun i => if i < 8 then layerValue profile j i else 0

private theorem register_bounds (p : Program) (profile : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (joinInstance (links p)) profile)
    (i : Nat) (pos : 0 < i) (inside : i ≤ (links p).length) (r : Nat) :
    0 ≤ valueAt (spine profile i) r ∧ valueAt (spine profile i) r ≤ 1/10 := by
  by_cases inRange : r < 10
  · let reg : Register := ⟨r, inRange⟩
    obtain ⟨_, mixed, _⟩ := (PathPolymatrixNash.isSolution_iff _ _ _).mp solution
    have located : i < (join (links p)).actions.length := by rw [join_playerCount]; omega
    have nonneg := (marginal_mass profile _ (checkMixedProfile_sound _ _ mixed) i located).1
    have sum := uniform p profile solution i pos inside reg
    rw [show valueAt (spine profile i) r = spine profile i (positiveMove reg) from valueAt_slot _ reg]
    apply And.intro
    · exact nonneg (positiveMove reg)
    · unfold mass at sum
      linarith [nonneg (negativeMove reg)]
  · simp [valueAt, inRange]

theorem layer_inUnit (p : Program) (profile : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (joinInstance (links p)) profile)
    (j : Nat) (inside : j ≤ p.length) : InUnit (layerState profile j) := by
  intro r
  have pos : 0 < variableIndex j := by simp [variableIndex]
  have dom := register_bounds p profile solution (variableIndex j) pos (variableIndex_le p inside) r
  unfold layerState layerValue
  split
  · constructor <;> linarith [dom.1, dom.2]
  · simp

private def rawValue (state : State) : Gate → Rat
  | .constant v => v.toRat
  | .copy i => state i
  | .add i k => state i + state k
  | .sub i k => state i - state k
  | .scale c i => c.toRat * state i

private theorem eval_eq (state : State) (gate : Gate) : gate.eval state = clip (rawValue state gate) := by
  cases gate <;> rfl

private theorem gate_scale (profile : Profile) (j : Nat) (g : Gate) (wellFormed : GateInRange g) :
    10 * linearValue (spine profile (variableIndex j)) g = rawValue (layerState profile j) g := by
  cases g with
  | constant v => unfold linearValue rawValue; ring
  | copy i => simp [linearValue, rawValue, layerState, layerValue, show i < 8 from wellFormed]
  | add i k =>
    obtain ⟨hi,hk⟩ := wellFormed
    simp only [linearValue, rawValue, layerState, layerValue, hi, hk, ↓reduceIte]
    ring
  | sub i k =>
    obtain ⟨hi,hk⟩ := wellFormed
    simp only [linearValue, rawValue, layerState, layerValue, hi, hk, ↓reduceIte]
    ring
  | scale c i =>
    simp only [linearValue, rawValue, layerState, layerValue, show i < 8 from wellFormed, ↓reduceIte]
    ring

theorem layers_equations (p : Program) (profile : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (joinInstance (links p)) profile)
    (wellFormed : ∀ step ∈ p, GateInRange step.gate)
    (j : Nat) (hj : j < p.length) : layerState profile (j+1) = p[j].run (layerState profile j) := by
  funext r
  by_cases small : r < 8
  · let slot : Register := ⟨r, by omega⟩
    have gate := forward_gate p profile solution j hj slot small
    have well : GateInRange (p[j].gateAt r) := by
      unfold Step.gateAt
      split
      · exact wellFormed _ (List.getElem_mem hj)
      · exact small
    simp only [layerState, small, ↓reduceIte, layerValue, Step.run]
    have eq := congrArg (fun v : Rat => 10 * v) gate
    change 10 * valueAt (spine profile (variableIndex (j+1))) r =
      10 * min (max (linearValue (spine profile (variableIndex j)) (p[j].gateAt r)) 0) (1/10) at eq
    rw [scaled_clamp, gate_scale _ _ _ well] at eq
    rw [eval_eq]
    exact eq
  · simp [layerState, Step.run, small]

theorem feedback_equations (p : Program) (profile : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (joinInstance (links p)) profile)
    (bit : Nat) (small : bit < 2) :
    layerState profile 0 bit = layerState profile p.length bit := by
  let slot : Register := ⟨8+bit, by omega⟩
  have copies (j : Nat) (hj : j < p.length) :
      layerValue profile j (feedbackRegister j p.length bit) =
        layerValue profile (j+1) (feedbackRegister (j+1) p.length bit) := by
    have gate := backward_gate p profile solution j hj slot (by change 8 ≤ 8+bit; omega)
    have source : (if j+1 == p.length then slot.val-8 else slot.val) =
        feedbackRegister (j+1) p.length bit := by
      simp [slot, feedbackRegister, Nat.add_comm]
    have target : (backTarget (j == 0) slot).val = feedbackRegister j p.length bit := by
      have ne : (j == p.length) = false := by simp [Nat.ne_of_lt hj]
      simp only [feedbackRegister, ne, Bool.or_false, backTarget, slot]
      split <;> simp
    change valueAt _ (backTarget (j == 0) slot).val =
      min (max (valueAt _ (if j+1 == p.length then slot.val - 8 else slot.val)) 0) (1/10) at gate
    rw [source, target] at gate
    have pos : 0 < variableIndex (j+1) := by simp [variableIndex]
    have bounds := register_bounds p profile solution _ pos (variableIndex_le _ (Nat.succ_le_of_lt hj))
      (feedbackRegister (j+1) p.length bit)
    rw [max_eq_left bounds.1, min_eq_left bounds.2] at gate
    exact congrArg (fun x : Rat => 10*x) gate
  have eq := return_eq (layerValue profile) p.length bit copies
  simpa [layerState, show bit < 8 by omega] using eq

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
