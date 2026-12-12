import TFNP.Data.GraphicalGame.ScoreBank
import TFNP.Data.Circuit.RationalTrace.Weight

/-! # Arithmetic precision bounds for graphical-game score circuits -/

namespace TFNP.GraphicalGame

open RationalCircuit

/-- The local recurrence for the weights of a block of arithmetic gates. -/
def Weighed (weight : Nat → Nat) (base : Nat) (gates : List Gate) : Prop :=
  ∀ i (hi : i < gates.length), weight (base + i) = gates[i].weight weight

theorem Weighed.append {w : Nat → Nat} {base : Nat} {first second : List Gate}
    (weighed : Weighed w base (first ++ second)) :
    Weighed w base first ∧ Weighed w (base + first.length) second := by
  constructor
  · intro i hi
    have h := weighed i (by simp only [List.length_append]; omega)
    simpa only [List.getElem_append_left hi] using h
  · intro i hi
    have h := weighed (first.length + i) (by simp only [List.length_append]; omega)
    rw [List.getElem_append_right (Nat.le_add_right ..)] at h
    simpa only [Nat.add_assoc, Nat.add_sub_cancel_left] using h

theorem inputGates_weighed (n : Nat) {w : Nat → Nat} (h : Weighed w 0 (inputGates n)) :
    ∀ i < n, w i = 1 := by
  intro i hi
  have eq := h i (by simpa only [inputGates_length])
  simpa only [inputGates, List.getElem_map, List.getElem_range, Gate.weight, Nat.zero_add] using eq

private theorem interpolation_weights {w : Nat → Nat} {base p a b bound : Nat}
    (hp : w p = 1) (ha : w a ≤ bound) (hb : w b ≤ bound)
    (checked : Weighed w base (interpolationGates base p a b)) :
    ∀ i < 5, w (base + i) ≤ bound + 1 := by
  have h0 : w (base + 0) = 1 := checked 0 (by change 0 < 5; decide)
  have h1 : w (base + 1) = max (w base) (w p) := checked 1 (by change 1 < 5; decide)
  have h2 : w (base + 2) = w (base + 1) + w a := checked 2 (by change 2 < 5; decide)
  have h3 : w (base + 3) = w p + w b := checked 3 (by change 3 < 5; decide)
  have h4 : w (base + 4) = max (w (base + 2)) (w (base + 3)) := checked 4 (by change 4 < 5; decide)
  simp only [Nat.add_zero] at h0
  rw [h0, hp, max_self] at h1
  rw [h1] at h2
  rw [hp] at h3
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · simp [h0]
  · omega
  · omega
  · omega
  · rw [h4, max_le_iff]
    omega

theorem PayoffTable.scoreWeights_le (table : PayoffTable) (pins : List Nat) (base : Nat)
    (action : Bool) {w : Nat → Nat} (light : ∀ pin ∈ pins, w pin = 1)
    (valid : table.valid pins.length = true)
    (checked : Weighed w base (table.scoreGates pins base action)) :
    ∀ i < table.gateCount, w (base + i) ≤ table.gateCount := by
  induction table generalizing base pins with
  | leaf zero one =>
    intro i hi
    have iz : i = 0 := by simpa [PayoffTable.gateCount] using hi
    subst i
    have head : w (base + 0) = 1 := checked 0 (by change 0 < 1; decide)
    exact head.le
  | branch zero one ihZero ihOne =>
    cases pins with
    | nil => simp [PayoffTable.valid] at valid
    | cons pin pins =>
      simp only [List.length_cons, PayoffTable.valid, Bool.and_eq_true] at valid
      simp only [PayoffTable.scoreGates, List.drop_succ_cons, List.drop_zero, List.headD_cons] at checked
      obtain ⟨children, rest⟩ := checked.append
      obtain ⟨left, right⟩ := children.append
      simp only [List.length_append, PayoffTable.scoreGates_length] at rest right
      let middle := base + zero.gateCount
      let fresh := middle + one.gateCount
      have lightTail j (member : j ∈ pins) := light j (List.mem_cons_of_mem _ member)
      have low := ihZero pins base lightTail valid.1 left
      have high := ihOne pins middle lightTail valid.2 right
      have lowOut : w (zero.outputWire base) ≤ zero.gateCount := by
        rw [PayoffTable.outputWire,
          show base + zero.gateCount - 1 = base + (zero.gateCount - 1) by
            have h := zero.gateCount_pos
            omega]
        exact low _ (by have h := zero.gateCount_pos; omega)
      have highOut : w (one.outputWire middle) ≤ one.gateCount := by
        rw [PayoffTable.outputWire,
          show middle + one.gateCount - 1 = middle + (one.gateCount - 1) by
            have h := one.gateCount_pos
            omega]
        exact high _ (by have h := one.gateCount_pos; omega)
      have atFresh : Weighed w fresh (interpolationGates fresh pin
          (zero.outputWire base) (one.outputWire middle)) := by
        simpa only [fresh, middle, Nat.add_assoc] using rest
      have last := interpolation_weights (bound := zero.gateCount + one.gateCount)
        (light pin List.mem_cons_self) (lowOut.trans (Nat.le_add_right ..))
        (highOut.trans (Nat.le_add_left ..)) atFresh
      intro i hi
      change i < zero.gateCount + one.gateCount + 5 at hi
      change w (base + i) ≤ zero.gateCount + one.gateCount + 5
      by_cases hleft : i < zero.gateCount
      · exact (low i hleft).trans (by omega)
      by_cases hright : i < zero.gateCount + one.gateCount
      · rw [show base + i = middle + (i - zero.gateCount) by dsimp [middle]; omega]
        exact (high _ (by omega)).trans (by omega)
      · rw [show base + i = fresh + (i - (zero.gateCount + one.gateCount)) by
          dsimp [fresh, middle]
          omega]
        exact (last _ (by omega)).trans (by omega)

theorem bank_weights_le (base : Nat) (players : List Player) {w : Nat → Nat}
    (forms : ∀ p ∈ players, p.table.valid p.neighbors.length = true)
    (light : ∀ p ∈ players, ∀ pin ∈ p.neighbors, w pin = 1)
    (checked : Weighed w base (bank base players).gates) :
    ∀ i < (bank base players).gates.length, w (base + i) ≤ (bank base players).gates.length := by
  induction players generalizing base with
  | nil => simp [bank]
  | cons p ps ih =>
    simp only [bank] at checked
    obtain ⟨first, tail⟩ := checked.append
    obtain ⟨low, high⟩ := first.append
    simp only [List.length_append, PayoffTable.scoreGates_length, ← Nat.add_assoc] at high tail
    have good := forms p List.mem_cons_self
    have inputs := light p List.mem_cons_self
    have lo := p.table.scoreWeights_le p.neighbors base false inputs good low
    have hi := p.table.scoreWeights_le p.neighbors (base + p.table.gateCount) true inputs good high
    have rest := ih (base + p.table.gateCount + p.table.gateCount)
      (fun q member => forms q (List.mem_cons_of_mem p member))
      (fun q member => light q (List.mem_cons_of_mem p member)) tail
    intro i inside
    simp only [bank, List.length_append, PayoffTable.scoreGates_length] at inside ⊢
    by_cases first : i < p.table.gateCount
    · exact (lo i first).trans (by omega)
    by_cases second : i < p.table.gateCount + p.table.gateCount
    · rw [show base + i = base + p.table.gateCount + (i - p.table.gateCount) by omega]
      exact (hi _ (by omega)).trans (by omega)
    · rw [show base + i =
        base + p.table.gateCount + p.table.gateCount + (i - (p.table.gateCount + p.table.gateCount)) by omega]
      exact (rest _ (by omega)).trans (by omega)

theorem scoreCircuit_weighed_le (g : Game) (valid : g.valid = true) {weights : Nat → Nat}
    (weighed : Weighed weights 0 (scoreCircuit g).gates) :
    ∀ i < (scoreCircuit g).gates.length, weights i ≤ (scoreCircuit g).gates.length + 1 := by
  let c := scoreCircuit g
  change Weighed weights 0 (inputGates g.players.length ++ (bank g.players.length g.players).gates) at weighed
  obtain ⟨input, rest⟩ := weighed.append
  rw [Nat.zero_add, inputGates_length] at rest
  have light := inputGates_weighed _ input
  have validPlayer (p : Player) (member : p ∈ g.players) :
      p.table.valid p.neighbors.length = true ∧ ∀ pin ∈ p.neighbors, pin < g.players.length := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
    have form := g.valid_player_iff.mp valid i hi
    rw [eq] at form
    have parts := (Player.valid_iff p _ _).mp form
    exact ⟨parts.2.2, fun pin present => (parts.1 pin present).1⟩
  have bound := bank_weights_le g.players.length g.players
    (fun p member => (validPlayer p member).1)
    (fun p member pin present => light pin ((validPlayer p member).2 pin present)) rest
  intro i hi
  have length : c.gates.length = g.players.length + (bank g.players.length g.players).gates.length := by
    simp only [c, scoreCircuit, List.length_append, inputGates_length]
  change i < c.gates.length at hi
  have inside : weights i ≤ c.gates.length + 1 := by
    by_cases head : i < g.players.length
    · rw [light i head]
      omega
    · have tail := bound (i - g.players.length) (by omega)
      rw [show g.players.length + (i - g.players.length) = i by omega] at tail
      omega
  exact inside

theorem scoreCircuit_weights (g : Game) (valid : g.valid = true) :
    let c := scoreCircuit g
    c.checkWeights (evaluateWeights [] c.gates) = true := by
  let c := scoreCircuit g
  let weights := readWeight (evaluateWeights [] c.gates)
  have ready : c.valid = true := scoreCircuit_valid g valid
  have weighed : Weighed weights 0 c.gates := by
    intro i hi
    simpa only [Nat.zero_add] using c.evaluatedWeight ready hi
  refine c.checkWeights_evaluated ready (fun i hi => ?_)
  exact (scoreCircuit_weighed_le g valid weighed i hi).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end TFNP.GraphicalGame
