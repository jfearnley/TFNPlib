import TFNP.Data.GraphicalGame.ScoreWeights

/-! # Score wires agree with exact expected payoffs -/

namespace TFNP.GraphicalGame

open RationalCircuit

theorem mixed_width {g : Game} {p : Profile} (h : mixed g p = true) :
    p.length = g.players.length :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1

theorem mixed_valid {g : Game} {p : Profile} (h : mixed g p = true) : ∀ q ∈ p, q.valid = true := by
  intro q member
  exact ((Polymatrix.Rational.probability_iff q).mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 q member)).1

theorem scorePins_values (g : Game) (valid : g.valid = true) {ports values : Nat → Rat}
    (eval : Evaluated ports values 0 (scoreCircuit g).gates) (i : Nat) (hi : i < g.players.length) :
    let pins := ((bank g.players.length g.players).pins[i]?).getD (0, 0)
    values pins.1 = g.players[i].value ports false ∧ values pins.2 = g.players[i].value ports true := by
  change Evaluated ports values 0
    (inputGates g.players.length ++ (bank g.players.length g.players).gates) at eval
  obtain ⟨inputs, scores⟩ := eval.append
  rw [Nat.zero_add, inputGates_length] at scores
  have atInput := inputGates_evaluated _ inputs
  have forms (player : Player) (member : player ∈ g.players) :
      player.table.valid player.neighbors.length = true := by
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp member
    have checked := (g.valid_player_iff.mp valid) j hj
    rw [eq] at checked
    exact (player.valid_iff _ _ |>.mp checked).2.2
  have our := bank_value g.players.length g.players forms scores i hi
  have neighbors := ((g.players[i].valid_iff _ _).mp ((g.valid_player_iff.mp valid) i hi)).1
  have payoff (action) : g.players[i].value values action =
      g.players[i].value ports action := by
    unfold Player.value
    congr 1
    apply List.map_congr_left
    intro j member
    exact atInput j (neighbors j member).1
  have inside : i < (bank g.players.length g.players).pins.length := by simpa only [bank_pins_length]
  simpa only [List.getElem?_eq_getElem inside, Option.getD_some, payoff] using our

theorem scoreCircuit_values (g : Game) (p : Profile) (valid : g.valid = true)
    (profile : mixed g p = true) (i : Nat) (hi : i < g.players.length) :
    let pins := ((bank g.players.length g.players).pins[i]?).getD (0, 0)
    let trace := (scoreCircuit g).evaluate p
    let probabilities := fun j => (probabilityAt p j).toRat
    (read trace pins.1).toRat = g.players[i].value probabilities false ∧
      (read trace pins.2).toRat = g.players[i].value probabilities true := by
  have width : (scoreCircuit g).inputs.length = p.length := by
    simp only [scoreCircuit, List.length_map, mixed_width profile]
  exact scorePins_values g valid
    ((scoreCircuit g).evaluated p (scoreCircuit_valid g valid) width
      (List.all_eq_true.mpr (mixed_valid profile))) i hi

end TFNP.GraphicalGame
