import TFNP.Data.Polymatrix.TwoAction
import TFNP.Problems.RestrictedPureCircuit
import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE.Gates

/-!
# Polymatrix interactions for restricted PureCircuit

Each output variable plays against its gate inputs. The input player
receives zero from that interaction, so consumers of a value cannot affect
the incentives of the variable supplying it.

## References

Deligkas, Fearnley, Hollender and Melissourgos, the payoff matrices in the
proof of Theorem 4.3 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE

open PureCircuit Polymatrix

def notMatrix : Matrix₂ := ⟨⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩⟩
def andMatrix : Matrix₂ := ⟨⟨1, 2⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 6⟩⟩
def purifyLeftMatrix : Matrix₂ := ⟨⟨1, 3⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 1⟩⟩
def purifyRightMatrix : Matrix₂ := ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 3⟩⟩

def gateEdges : Gate → List Edge₂
  | .nor .. => []
  | .not input out => [Edge₂.incentive out input notMatrix]
  | .and a b out => [Edge₂.incentive out a andMatrix, Edge₂.incentive out b andMatrix]
  | .purify input l r => [Edge₂.incentive l input purifyLeftMatrix,
      Edge₂.incentive r input purifyRightMatrix]

def build (instanceData : RestrictedPureCircuit.Instance) : TwoActionGame :=
  ⟨instanceData.circuit.nodes, instanceData.circuit.gates.flatMap gateEdges⟩

ptime_compile build

def decodeRational (r : Rational) : Value :=
  if r.numerator == 0 then .zero
  else if r.numerator == Int.ofNat r.denominator then .one
  else .indeterminate

theorem decodeRational_correct (r : Rational) (positive : r.denominator ≠ 0) :
    decodeRational r = decode r.toRat := by
  have zero : r.toRat = 0 ↔ r.numerator = 0 := Rat.mkRat_eq_zero positive
  have one : r.toRat = 1 ↔ r.numerator = Int.ofNat r.denominator := by
    change mkRat r.numerator r.denominator = mkRat 1 1 ↔ _
    rw [Rat.mkRat_eq_iff positive (by decide)]
    simp
  simp [decodeRational, decode, zero, one]

ptime_encoding profileEncoding : List Rational

def recoverAssignment (profile : List Rational) : List Value :=
  profile.map decodeRational

ptime_compile recoverAssignment

private theorem matrix_not_gain (p : Rat) : notMatrix.gain p = notGain p := by
  change ((1 - p) * (1 : Rat) + p * 0) - ((1 - p) * 0 + p * 1) = _
  simp [notGain]

private theorem matrix_and_gain (p q : Rat) : andMatrix.gain p + andMatrix.gain q = andGain p q := by
  simp only [andMatrix, Matrix₂.gain, Matrix₂.expected, Matrix₂.entry, Rational.toRat,
    Rat.mkRat_eq_div, andGain]
  norm_num
  linarith

private theorem matrix_left_gain (p : Rat) : purifyLeftMatrix.gain p = purifyLeftGain p := by
  simp only [purifyLeftMatrix, Matrix₂.gain, Matrix₂.expected, Matrix₂.entry, Rational.toRat,
    Rat.mkRat_eq_div, purifyLeftGain]
  norm_num
  linarith

private theorem matrix_right_gain (p : Rat) : purifyRightMatrix.gain p = purifyRightGain p := by
  simp only [purifyRightMatrix, Matrix₂.gain, Matrix₂.expected, Matrix₂.entry, Rational.toRat,
    Rat.mkRat_eq_div, purifyRightGain]
  norm_num
  linarith

def localGain (gate : Gate) (p : Nat → Rat) (player : Nat) : Rat :=
  ((gateEdges gate).map fun e => e.gain p player).sum

theorem localGain_not (p : Nat → Rat) (a out : Nat) :
    localGain (.not a out) p out = notGain (p a) := by
  simp [localGain, gateEdges, Edge₂.incentive_gain, matrix_not_gain]

theorem localGain_and (p : Nat → Rat) (a b out : Nat) :
    localGain (.and a b out) p out = andGain (p a) (p b) := by
  simp [localGain, gateEdges, Edge₂.incentive_gain, matrix_and_gain]

theorem localGain_purify_left (p : Nat → Rat) (a l r : Nat) (distinct : l ≠ r) :
    localGain (.purify a l r) p l = purifyLeftGain (p a) := by
  simp [localGain, gateEdges, Edge₂.incentive_gain, distinct, matrix_left_gain]

theorem localGain_purify_right (p : Nat → Rat) (a l r : Nat) (distinct : l ≠ r) :
    localGain (.purify a l r) p r = purifyRightGain (p a) := by
  simp [localGain, gateEdges, Edge₂.incentive_gain, distinct.symm, matrix_right_gain]

theorem localGain_eq_zero (gate : Gate) (p : Nat → Rat) (i : Nat)
    (h : i ∉ gate.outputs) : localGain gate p i = 0 := by
  cases gate <;> simp_all [Gate.outputs, localGain, gateEdges, Edge₂.incentive_gain]

theorem game_gain_sum (x : RestrictedPureCircuit.Instance) (p : Nat → Rat) (i : Nat) :
    (build x).gain p i = (x.circuit.gates.map (fun g => localGain g p i)).sum := by
  simp only [build, TwoActionGame.gain, List.map_flatMap]
  generalize x.circuit.gates = gates
  induction gates with
  | nil => rfl
  | cons g tail ih =>
    rw [List.flatMap_cons, List.sum_append, ih]
    rfl


theorem noContributions (gates : List Gate) (contribution : Gate → Rat) (i : Nat)
    (zero : ∀ g, i ∉ g.outputs → contribution g = 0)
    (h : i ∉ gates.flatMap Gate.outputs) : (gates.map contribution).sum = 0 := by
  induction gates with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    simp [zero g h.1, ih h.2]

theorem contribution_of_output (gates : List Gate) (g : Gate) (member : g ∈ gates)
    (nodup : (gates.flatMap Gate.outputs).Nodup) (contribution : Gate → Rat) (i : Nat)
    (zero : ∀ g, i ∉ g.outputs → contribution g = 0)
    (output : i ∈ g.outputs) : (gates.map contribution).sum = contribution g := by
  induction gates with
  | nil => simp at member
  | cons head tail ih =>
    have separated := (List.nodup_flatMap.mp nodup).2
    rw [List.pairwise_cons] at separated
    have allOutputs : (head.outputs ++ tail.flatMap Gate.outputs).Nodup := by
      simpa only [List.flatMap_cons] using nodup
    have tailNoDup := (List.nodup_append'.mp allOutputs).2.1
    rcases List.mem_cons.mp member with rfl | inTail
    · have absent : i ∉ tail.flatMap Gate.outputs := by
        intro same
        obtain ⟨other, belongs, h⟩ := List.mem_flatMap.mp same
        exact (List.disjoint_left.mp (separated.1 other belongs) output h)
      simp [noContributions tail contribution i zero absent]
    · have absent : i ∉ head.outputs := fun same =>
        List.disjoint_left.mp (separated.1 g inTail) same output
      simp [zero head absent, ih inTail tailNoDup]

theorem outputs_nodup (x : RestrictedPureCircuit.Instance) (valid : x.valid = true) :
    (x.circuit.gates.flatMap Gate.outputs).Nodup := by
  have h := valid
  simp only [RestrictedPureCircuit.Instance.valid, Bool.and_eq_true, beq_iff_eq] at h
  have circ := h.1.1.1.1.1.1
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, beq_iff_eq] at circ
  exact List.nodup_iff_length_dedup_eq.mpr (circ.2.trans circ.1.2.symm)

def decodedAssignment (x : RestrictedPureCircuit.Instance) (p : Nat → Rat) : List Value :=
  (List.range x.circuit.nodes.length).map fun i => decode (p i)

private theorem decoded_read (x : RestrictedPureCircuit.Instance) (p : Nat → Rat) (i : Nat)
    (h : i < x.circuit.nodes.length) :
    Gate.read (decodedAssignment x p) i = decode (p i) := by
  have hr : i < (List.range x.circuit.nodes.length).length := by simpa using h
  simp [Gate.read, decodedAssignment, List.getElem?_eq_getElem hr]

/-- Every output's incentive comes from its producing gate. Consequently
the support inequalities of the constructed game certify every decoded gate. -/
theorem decoded_gates (x : RestrictedPureCircuit.Instance) (p : Nat → Rat) (ε : Rat)
    (valid : x.valid = true) (threshold : ε < 1 / 3)
    (bounded : ∀ i, InUnit (p i))
    (support : ∀ i < x.circuit.nodes.length, WellSupported ε (p i) ((build x).gain p i)) :
    x.circuit.gates.all (Gate.accepts (decodedAssignment x p)) = true := by
  apply List.all_eq_true.mpr
  intro gate member
  have h := valid
  simp only [RestrictedPureCircuit.Instance.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have legal := h.1.1.1.1.2 gate member
  have good := h.1.1.1.1.1.1
  simp only [PureCircuit.Instance.valid, Bool.and_eq_true, List.all_eq_true] at good
  have wellFormed := good.1.1 gate member
  have gain (i : Nat) (hi : i ∈ gate.outputs) : (build x).gain p i = localGain gate p i := by
    rw [game_gain_sum, contribution_of_output _ gate member (outputs_nodup x valid) _ i
      (fun g => localGain_eq_zero g p i) hi]
  have inRange (i : Nat) (hi : i ∈ gate.inputs ++ gate.outputs) : i < x.circuit.nodes.length := by
    simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at wellFormed
    exact wellFormed.1 i hi
  have pureValue (i : Nat) (hi : i ∈ gate.inputs ++ gate.outputs) :
      Gate.read (decodedAssignment x p) i = decode (p i) := decoded_read x p i (inRange i hi)
  cases gate with
  | nor a b o => simp [RestrictedPureCircuit.permitted] at legal
  | not a o =>
    have supported := support o (inRange o (by simp [Gate.inputs, Gate.outputs]))
    rw [gain o (by simp [Gate.outputs]), localGain_not] at supported
    simpa only [Gate.accepts, pureValue a (by simp [Gate.inputs, Gate.outputs]),
      pureValue o (by simp [Gate.inputs, Gate.outputs])] using not_gate threshold (bounded o) supported
  | and a b o =>
    have supported := support o (inRange o (by simp [Gate.inputs, Gate.outputs]))
    rw [gain o (by simp [Gate.outputs]), localGain_and] at supported
    simpa only [Gate.accepts, pureValue a (by simp [Gate.inputs, Gate.outputs]),
      pureValue b (by simp [Gate.inputs, Gate.outputs]),
      pureValue o (by simp [Gate.inputs, Gate.outputs])] using
        and_gate threshold (bounded a) (bounded b) (bounded o) supported
  | purify a l r =>
    have distinct : l ≠ r := by
      have nodup := (List.nodup_flatMap.mp (outputs_nodup x valid)).1 _ member
      simpa [Gate.outputs] using nodup
    have lSupport := support l (inRange l (by simp [Gate.inputs, Gate.outputs]))
    have rSupport := support r (inRange r (by simp [Gate.inputs, Gate.outputs]))
    rw [gain l (by simp [Gate.outputs]), localGain_purify_left _ _ _ _ distinct] at lSupport
    rw [gain r (by simp [Gate.outputs]), localGain_purify_right _ _ _ _ distinct] at rSupport
    simpa only [Gate.accepts, pureValue a (by simp [Gate.inputs, Gate.outputs]),
      pureValue l (by simp [Gate.inputs, Gate.outputs]),
      pureValue r (by simp [Gate.inputs, Gate.outputs])] using
        purify_gate threshold (bounded l) (bounded r) lSupport rSupport

end TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE
