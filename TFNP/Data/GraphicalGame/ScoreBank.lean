import TFNP.Data.GraphicalGame.PayoffCircuit
import TFNP.Data.GraphicalGame.Validity

/-! # Score circuits for all players in a graphical game -/

namespace TFNP.GraphicalGame

open PTime.Encoding RationalCircuit

structure ScoreBank where
  gates : List Gate
  pins : List (Nat × Nat)
  deriving BinaryEncoding

def bank (base : Nat) : List Player → ScoreBank
  | [] => ⟨[], []⟩
  | player :: rest =>
    let table := player.table
    let width := table.gateCount
    let high := base + width
    let tail := bank (high + width) rest
    ⟨table.scoreGates player.neighbors base false ++
      table.scoreGates player.neighbors high true ++ tail.gates,
      (table.outputWire base, table.outputWire high) :: tail.pins⟩

def inputGates (n : Nat) : List Gate :=
  (List.range n).map Gate.input

def scoreCircuit (g : Game) : Circuit :=
  let n := g.players.length
  let scores := bank n g.players
  ⟨g.players.map (fun _ => ()), inputGates n ++ scores.gates,
    scores.pins.flatMap (fun wires => [wires.1, wires.2])⟩

@[simp] theorem bank_pins_length (base : Nat) (players : List Player) :
    (bank base players).pins.length = players.length := by
  induction players generalizing base with
  | nil => rfl
  | cons head tail ih => simp [bank, ih]

@[simp] theorem inputGates_length (n : Nat) : (inputGates n).length = n := by simp [inputGates]

theorem inputGates_valid (n : Nat) : validGates n 0 (inputGates n) = true := by
  have all (ids : List Nat) (available : ∀ i ∈ ids, i < n) (base : Nat) :
      validGates n base (ids.map Gate.input) = true := by
    induction ids generalizing base with
    | nil => rfl
    | cons i rest ih =>
      exact Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (available i List.mem_cons_self),
          ih (fun j hj => available j (List.mem_cons_of_mem i hj)) (base + 1)⟩
  exact all (List.range n) (fun _ => List.mem_range.mp) 0

theorem inputGates_evaluated (n : Nat) {ports values : Nat → Rat}
    (checked : Evaluated ports values 0 (inputGates n)) : ∀ i < n, values i = ports i := by
  intro i hi
  have eq := checked i (by simpa only [inputGates_length])
  simpa only [Nat.zero_add, inputGates, List.getElem_map, List.getElem_range, Gate.eval] using eq

private theorem bank_valid (ports base : Nat) (players : List Player)
    (forms : ∀ player ∈ players, player.table.valid player.neighbors.length = true)
    (early : ∀ player ∈ players, ∀ pin ∈ player.neighbors, pin < base) :
    validGates ports base (bank base players).gates = true := by
  induction players generalizing base with
  | nil => rfl
  | cons p ps ih =>
    have shape := forms p List.mem_cons_self
    have wires := early p List.mem_cons_self
    have low := p.table.scoreGates_valid ports base p.neighbors false wires shape
    have high := p.table.scoreGates_valid ports (base + p.table.gateCount) p.neighbors true
      (fun pin present => (wires pin present).trans_le (Nat.le_add_right ..)) shape
    have rest := ih (base + p.table.gateCount + p.table.gateCount)
      (fun player member => forms player (List.mem_cons_of_mem p member))
      (fun player member pin present => (early player (List.mem_cons_of_mem p member) pin present).trans_le
        (by omega))
    simpa only [bank, validGates_append, List.length_append, PayoffTable.scoreGates_length,
      Bool.and_eq_true, Nat.add_assoc] using And.intro (And.intro low high) rest

theorem bank_pins_bounded (base : Nat) (players : List Player) :
    ∀ pair ∈ (bank base players).pins,
      pair.1 < base + (bank base players).gates.length ∧ pair.2 < base + (bank base players).gates.length := by
  induction players generalizing base with
  | nil => simp [bank]
  | cons p ps ih =>
    intro pair member
    simp only [bank, List.mem_cons] at member
    simp only [bank, List.length_append, PayoffTable.scoreGates_length]
    rcases member with rfl | tail
    · have low := p.table.outputWire_lt base
      have high := p.table.outputWire_lt (base + p.table.gateCount)
      exact ⟨by simp only; omega, by simp only; omega⟩
    · simpa only [Nat.add_assoc] using ih (base + p.table.gateCount + p.table.gateCount) pair tail

private theorem player_member_valid {g : Game} (valid : g.valid = true) {p : Player} (hp : p ∈ g.players) :
    p.table.valid p.neighbors.length = true ∧ ∀ j ∈ p.neighbors, j < g.players.length := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hp
  have form := (g.valid_player_iff.mp valid) i hi
  rw [eq] at form
  have facts := (p.valid_iff _ _).mp form
  exact ⟨facts.2.2, fun j hj => (facts.1 j hj).1⟩

theorem scoreCircuit_valid (g : Game) (valid : g.valid = true) : (scoreCircuit g).valid = true := by
  unfold scoreCircuit Circuit.valid
  simp only [List.length_map, validGates_append, inputGates_length, Nat.zero_add, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨inputGates_valid _, bank_valid _ _ _ (fun _ member => (player_member_valid valid member).1)
    (fun _ member => (player_member_valid valid member).2)⟩, ?_⟩
  intro pin present
  obtain ⟨pair, inBank, side⟩ := List.mem_flatMap.mp present
  have bounded := bank_pins_bounded g.players.length g.players pair inBank
  simp only [List.mem_cons, List.not_mem_nil, or_false] at side
  rcases side with rfl | rfl
  · simpa only [List.length_append, inputGates_length] using bounded.1
  · simpa only [List.length_append, inputGates_length] using bounded.2

theorem bank_value (base : Nat) (players : List Player) {ports values : Nat → Rat}
    (forms : ∀ player ∈ players, player.table.valid player.neighbors.length = true)
    (checked : Evaluated ports values base (bank base players).gates) (i : Nat) (hi : i < players.length) :
    let wires := (bank base players).pins[i]'(by simpa only [bank_pins_length])
    values wires.1 = players[i].value values false ∧ values wires.2 = players[i].value values true := by
  induction players generalizing base i with
  | nil => simp at hi
  | cons p ps ih =>
    simp only [bank] at checked
    obtain ⟨first, rest⟩ := checked.append
    obtain ⟨low, high⟩ := first.append
    simp only [List.length_append, PayoffTable.scoreGates_length, ← Nat.add_assoc] at high rest
    cases i with
    | zero =>
      have shape := forms p List.mem_cons_self
      exact ⟨p.table.scoreGates_value p.neighbors base false shape low,
        p.table.scoreGates_value p.neighbors (base + p.table.gateCount) true shape high⟩
    | succ i =>
      exact ih (base + p.table.gateCount + p.table.gateCount)
        (fun player member => forms player (List.mem_cons_of_mem p member)) rest i
        (Nat.lt_of_succ_lt_succ hi)

end TFNP.GraphicalGame
