import TFNP.Data.GraphicalGame.ScoreWeights
import TFNP.Problems.Brouwer.Semantics

/-!
# The graphical-game best-response update as a Brouwer circuit

For a player who assigns probability `p` to action one, the update adds
the expected payoff of action one and subtracts the expected payoff of
action zero. The Brouwer problem clamps this value to the unit interval.
-/

namespace TFNP.GraphicalGameToBrouwer

open GraphicalGame RationalCircuit

def updates (fresh player : Nat) : List (Nat × Nat) → List Gate
  | [] => []
  | (low, high) :: rest =>
    .sub high low :: .add player fresh :: updates (fresh + 2) (player + 1) rest

def updateCircuit (g : Game) : Circuit :=
  let scores := scoreCircuit g
  let base := scores.gates.length
  let pins := (bank g.players.length g.players).pins
  ⟨scores.inputs, scores.gates ++ updates base 0 pins,
    (List.range g.players.length).map (fun i => base + 2 * i + 1)⟩

def lipschitz (g : Game) : Nat := 1 + 2 * g.players.length

def precision (ε : Rational) (g : Game) : Nat :=
  16 * (ε.denominator + 1) * (g.players.length + 1)

def instanceMap (input : Rational × Game) : Brouwer.Instance :=
  let (ε, g) := input
  let circuit := updateCircuit g
  let lipschitzBound := lipschitz g
  let step := precision ε g
  ⟨circuit, evaluateWeights [] circuit.gates, (lipschitzBound + 2) * step,
    ⟨1, step⟩, lipschitzBound⟩

@[simp] theorem updates_length (fresh player : Nat) (pins : List (Nat × Nat)) :
    (updates fresh player pins).length = 2 * pins.length := by
  induction pins generalizing fresh player with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨low, high⟩
    simp only [updates, List.length_cons, ih, Nat.mul_succ]

private theorem updates_valid (ports fresh player : Nat) (pins : List (Nat × Nat))
    (playerRange : player + pins.length ≤ fresh)
    (ready : ∀ pair ∈ pins, pair.1 < fresh ∧ pair.2 < fresh) :
    validGates ports fresh (updates fresh player pins) = true := by
  induction pins generalizing fresh player with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨low, high⟩ := pair
    have prior := ready (low, high) List.mem_cons_self
    have more : validGates ports (fresh + 2) (updates (fresh + 2) (player + 1) rest) = true :=
      ih (fresh + 2) (player + 1) (by simp only [List.length_cons] at playerRange; omega)
        (fun q member => ⟨(ready q (List.mem_cons_of_mem _ member)).1.trans_le (by omega),
          (ready q (List.mem_cons_of_mem _ member)).2.trans_le (by omega)⟩)
    simp only [updates, validGates, Gate.ready, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨prior.2, prior.1⟩, ⟨by simp only [List.length_cons] at playerRange; omega, by omega⟩,
      by simpa only [Nat.add_assoc] using more⟩

theorem updateCircuit_valid (g : Game) (valid : g.valid = true) : (updateCircuit g).valid = true := by
  let scores := scoreCircuit g
  let pins := (bank g.players.length g.players).pins
  let base := scores.gates.length
  have baseEnough : g.players.length ≤ base := by
    simp only [base, scores, scoreCircuit, List.length_append, inputGates_length]
    exact Nat.le_add_right ..
  have evaluated := updates_valid scores.inputs.length base 0 pins
    (by simpa only [pins, bank_pins_length, Nat.zero_add] using baseEnough)
    (fun pair member => by
      have h := bank_pins_bounded g.players.length g.players pair member
      simpa only [base, scores, scoreCircuit, List.length_append, inputGates_length] using h)
  unfold updateCircuit Circuit.valid
  simp only [validGates_append, Nat.zero_add, List.length_append, updates_length, bank_pins_length,
    Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨(Bool.and_eq_true_iff.mp (scoreCircuit_valid g valid)).1, evaluated⟩, ?_⟩
  intro out found
  obtain ⟨i, hi, rfl⟩ := found
  omega

theorem updateCircuit_square (g : Game) :
    (updateCircuit g).inputs.length = (updateCircuit g).outputs.length := by
  simp only [updateCircuit, scoreCircuit, List.length_map, List.length_range]

end TFNP.GraphicalGameToBrouwer
