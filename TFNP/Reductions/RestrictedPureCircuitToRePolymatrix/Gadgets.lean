import TFNP.Problems.RePolymatrix
import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE.Construction

/-!
# Integer payoff gadgets for RestrictedPureCircuit

Each gate contributes only to its outputs' incentives. The nonzero
matrices are the NOT matrix and the two diagonal matrices with entries
one and two. These implement Boolean and purification behavior for
every additive error strictly below one half.

## References

Batziou, Fearnley, Ghosh and Savani, Appendix A of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.RestrictedPureCircuitToRePolymatrix

open PureCircuit Polymatrix
open RestrictedPureCircuitToRestrictedPolymatrixWSNE
  (notMatrix notGain decode forceZero forceOne decodedAssignment contribution_of_output outputs_nodup)

def favorZero : Matrix₂ := ⟨RePolymatrix.two, Rational.zero, Rational.zero, Rational.one⟩
def favorOne : Matrix₂ := ⟨Rational.one, Rational.zero, Rational.zero, RePolymatrix.two⟩

def gateEdges : Gate → List Edge₂
  | .nor .. => []
  | .not a o => [Edge₂.incentive o a notMatrix]
  | .and a b o => [Edge₂.incentive o a favorZero, Edge₂.incentive o b favorZero]
  | .purify a l r => [Edge₂.incentive l a favorOne, Edge₂.incentive r a favorZero]

def buildGame (x : RestrictedPureCircuit.Instance) : TwoActionGame :=
  ⟨x.circuit.nodes, x.circuit.gates.flatMap gateEdges⟩

private theorem not_gain (p : Rat) : notMatrix.gain p = notGain p := by
  simp [notMatrix, Matrix₂.gain, Matrix₂.expected, Matrix₂.entry, Rational.toRat_eq_div, notGain]

private theorem zero_gain (p : Rat) : favorZero.gain p = p - 2 * (1 - p) := by
  norm_num [favorZero, Matrix₂.gain, Matrix₂.expected, Matrix₂.entry,
    RePolymatrix.two, Rational.toRat_eq_div, Rational.zero, Rational.one]
  ring

private theorem one_gain (p : Rat) : favorOne.gain p = 2 * p - (1 - p) := by
  norm_num [favorOne, Matrix₂.gain, Matrix₂.expected, Matrix₂.entry,
    RePolymatrix.two, Rational.toRat_eq_div, Rational.zero, Rational.one]
  ring

private theorem not_correct {ε p out : Rat} (threshold : ε < 1 / 2) (bounded : InUnit out)
    (support : WellSupported ε out (notGain p)) :
    Gate.acceptsNot (decode p) (decode out) = true := by
  by_cases p0 : p = 0
  · have h := forceOne bounded support (by unfold notGain; rw [p0]; linarith)
    simp [decode, p0, h, Gate.acceptsNot]
  · by_cases p1 : p = 1
    · have h := forceZero bounded support (by unfold notGain; rw [p1]; linarith)
      simp [decode, p1, h, Gate.acceptsNot]
    · simp [decode, p0, p1, Gate.acceptsNot]

private theorem and_correct {ε p q out : Rat} (threshold : ε < 1 / 2)
    (pBound : InUnit p) (qBound : InUnit q) (bounded : InUnit out)
    (support : WellSupported ε out ((p - 2 * (1 - p)) + (q - 2 * (1 - q)))) :
    Gate.acceptsAnd (decode p) (decode q) (decode out) = true := by
  by_cases p0 : p = 0
  · have h := forceZero bounded support (by rw [p0]; linarith [qBound.2])
    simp [decode, p0, h, Gate.acceptsAnd]
  · by_cases q0 : q = 0
    · have h := forceZero bounded support (by rw [q0]; linarith [pBound.2])
      simp [decode, p0, q0, h, Gate.acceptsAnd]
    · by_cases p1 : p = 1 <;> by_cases q1 : q = 1
      · have h := forceOne bounded support (by rw [p1, q1]; linarith)
        simp [decode, p1, q1, h, Gate.acceptsAnd]
      · simp [decode, q0, p1, q1, Gate.acceptsAnd]
      · simp [decode, p0, p1, q1, Gate.acceptsAnd]
      · simp [decode, p0, q0, p1, q1, Gate.acceptsAnd]

private theorem purify_correct {ε p left right : Rat} (threshold : ε < 1 / 2)
    (leftBound : InUnit left) (rightBound : InUnit right)
    (leftSupport : WellSupported ε left (2 * p - (1 - p)))
    (rightSupport : WellSupported ε right (p - 2 * (1 - p))) :
    Gate.acceptsPurify (decode p) (decode left) (decode right) = true := by
  have leftOne (h : 1 / 2 ≤ p) : left = 1 := forceOne leftBound leftSupport (by linarith)
  have rightZero (h : p ≤ 1 / 2) : right = 0 := forceZero rightBound rightSupport (by linarith)
  by_cases p0 : p = 0
  · have hl := forceZero leftBound leftSupport (by rw [p0]; linarith)
    have hr := rightZero (by rw [p0]; norm_num)
    simp [decode, p0, hl, hr, Gate.acceptsPurify]
  · by_cases p1 : p = 1
    · have hl := leftOne (by rw [p1]; norm_num)
      have hr := forceOne rightBound rightSupport (by rw [p1]; linarith)
      simp [decode, p1, hl, hr, Gate.acceptsPurify]
    · rcases le_total p (1 / 2) with h | h
      · simp [decode, p0, p1, rightZero h, Gate.acceptsPurify]
      · simp [decode, p0, p1, leftOne h, Gate.acceptsPurify]

private def localGain (gate : Gate) (p : Nat → Rat) (i : Nat) : Rat :=
  ((gateEdges gate).map fun e => e.gain p i).sum

private theorem localGain_absent (gate : Gate) (p : Nat → Rat) (i : Nat)
    (h : i ∉ gate.outputs) : localGain gate p i = 0 := by
  cases gate <;> simp_all [Gate.outputs, localGain, gateEdges, Edge₂.incentive_gain]

private theorem game_gain (x : RestrictedPureCircuit.Instance) (g : Gate) (member : g ∈ x.circuit.gates)
    (valid : x.valid = true) (p : Nat → Rat) (i : Nat) (output : i ∈ g.outputs) :
    (buildGame x).gain p i = localGain g p i := by
  have all : (buildGame x).gain p i = (x.circuit.gates.map (fun gate => localGain gate p i)).sum := by
    simp only [buildGame, TwoActionGame.gain, List.map_flatMap]
    generalize x.circuit.gates = gates
    induction gates with
    | nil => rfl
    | cons gate rest ih => rw [List.flatMap_cons, List.sum_append, ih]; rfl
  rw [all, contribution_of_output _ g member (outputs_nodup x valid) _ i (fun gate => localGain_absent gate p i) output]

theorem decoded_gates (x : RestrictedPureCircuit.Instance) (p : Nat → Rat) (ε : Rat)
    (valid : x.valid = true) (threshold : ε < 1 / 2) (bounded : ∀ i, InUnit (p i))
    (support : ∀ i < x.circuit.nodes.length, WellSupported ε (p i) ((buildGame x).gain p i)) :
    x.circuit.gates.all (Gate.accepts (decodedAssignment x p)) = true := by
  apply List.all_eq_true.mpr
  intro gate member
  have h := valid
  simp only [RestrictedPureCircuit.Instance.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have permitted := h.1.1.1.1.2 gate member
  have form := h.1.1.1.1.1.1
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true] at form
  have wellFormed := form.1.1 gate member
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at wellFormed
  have bound (i : Nat) (hi : i ∈ gate.inputs ++ gate.outputs) : i < x.circuit.nodes.length :=
    wellFormed.1 i hi
  have read (i : Nat) (hi : i ∈ gate.inputs ++ gate.outputs) :
      Gate.read (decodedAssignment x p) i = decode (p i) := by
    simp [Gate.read, decodedAssignment, List.getElem?_range (bound i hi)]
  have localSupport (i : Nat) (hi : i ∈ gate.outputs) : WellSupported ε (p i) (localGain gate p i) := by
    rw [← game_gain x gate member valid p i hi]
    exact support i (bound i (List.mem_append_right _ hi))
  cases gate with
  | nor a b o => simp [RestrictedPureCircuit.permitted] at permitted
  | not a o =>
    have s := localSupport o (by simp [Gate.outputs])
    have gains : localGain (.not a o) p o = notGain (p a) := by
      simp [localGain, gateEdges, Edge₂.incentive_gain, not_gain]
    rw [gains] at s
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read o (by simp [Gate.inputs, Gate.outputs])] using not_correct threshold (bounded o) s
  | and a b o =>
    have s := localSupport o (by simp [Gate.outputs])
    have gains : localGain (.and a b o) p o = (p a - 2 * (1 - p a)) + (p b - 2 * (1 - p b)) := by
      simp [localGain, gateEdges, Edge₂.incentive_gain, zero_gain]
    rw [gains] at s
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read b (by simp [Gate.inputs, Gate.outputs]), read o (by simp [Gate.inputs, Gate.outputs])] using
        and_correct threshold (bounded a) (bounded b) (bounded o) s
  | purify a l r =>
    have distinct : l ≠ r := by
      have nodup := (List.nodup_flatMap.mp (outputs_nodup x valid)).1 _ member
      simpa [Gate.outputs] using nodup
    have ls := localSupport l (by simp [Gate.outputs])
    have rs := localSupport r (by simp [Gate.outputs])
    have lGain : localGain (.purify a l r) p l = 2 * p a - (1 - p a) := by
      simp [localGain, gateEdges, Edge₂.incentive_gain, distinct, one_gain]
    have rGain : localGain (.purify a l r) p r = p a - 2 * (1 - p a) := by
      simp [localGain, gateEdges, Edge₂.incentive_gain, distinct.symm, zero_gain]
    rw [lGain] at ls
    rw [rGain] at rs
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read l (by simp [Gate.inputs, Gate.outputs]), read r (by simp [Gate.inputs, Gate.outputs])] using
        purify_correct threshold (bounded l) (bounded r) ls rs

end TFNP.RestrictedPureCircuitToRePolymatrix
