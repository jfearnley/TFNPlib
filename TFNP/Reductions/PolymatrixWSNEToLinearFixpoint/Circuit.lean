import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.PlayerCircuit
import TFNP.Problems.LinearFixpoint.Weights

/-! # Combining the players' projected payoff circuits -/

namespace TFNP.Polymatrix

open RationalCircuit

private def playerOffsets (start : Nat) : List Nat → List Nat
  | [] => []
  | width :: widths => start :: playerOffsets (start + width) widths

private def playerBlocks (g : Game) (coordinates : List (Nat × Nat)) (fresh : Nat) (players : List Nat) :
    List PlayerBlock :=
  let widths := players.map (playerCircuitWidth g coordinates)
  let starts := playerOffsets fresh widths
  (players.zip starts).map fun (i, start) => playerCircuit g coordinates i start

private def circuitWithPlayers (g : Game) (coordinates : List (Nat × Nat)) (players : List Nat) : Circuit :=
  let n := coordinates.length
  let blocks := playerBlocks g coordinates n players
  ⟨List.replicate n (), (List.range n).map Gate.input ++ blocks.flatMap PlayerBlock.gates,
    blocks.flatMap PlayerBlock.pins⟩

/-- A cube self-map whose fixed points are well-supported equilibria. -/
def gameCircuit (g : Game) : Circuit :=
  circuitWithPlayers g g.actionPairs (List.range g.actions.length)

private theorem blocks_cons (g : Game) (coordinates : List (Nat × Nat)) (fresh player : Nat) (players : List Nat) :
    playerBlocks g coordinates fresh (player :: players) =
      playerCircuit g coordinates player fresh ::
        playerBlocks g coordinates (fresh + playerCircuitWidth g coordinates player) players := rfl

private theorem inputGates_valid (ports fresh : Nat) (indices : List Nat) (ready : ∀ i ∈ indices, i < ports) :
    validGates ports fresh (indices.map Gate.input) = true := by
  induction indices generalizing fresh with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.map_cons, validGates, Gate.ready, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ready i (List.mem_cons_self ..), ih (fresh + 1) (fun a ha => ready a (List.mem_cons_of_mem _ ha))⟩

private theorem inputGates_linear (fresh : Nat) (indices : List Nat) : LinearBlock fresh (indices.map Gate.input) := by
  intro a b member
  obtain ⟨i, _, eq⟩ := List.mem_map.mp member
  cases eq

private theorem playerBank_length (g : Game) (coordinates : List (Nat × Nat)) (fresh : Nat) (players : List Nat) :
    ((playerBlocks g coordinates fresh players).flatMap PlayerBlock.pins).length =
      (players.flatMap fun i => (List.range (g.actionCount i)).map (i, ·)).length := by
  induction players generalizing fresh with
  | nil => rfl
  | cons i players ih =>
    simp only [blocks_cons, List.flatMap_cons, List.length_append, playerCircuit_pinCount, ih,
      List.length_map, List.length_range]

private theorem playerBank_valid (g : Game) (ports fresh : Nat) (players : List Nat)
    (sourceReady : g.actionPairs.length ≤ fresh) (legal : ∀ i ∈ players, i < g.actions.length) (valid : g.valid = true) :
    let blocks := playerBlocks g g.actionPairs fresh players
    validGates ports fresh (blocks.flatMap PlayerBlock.gates) = true ∧
      LinearBlock fresh (blocks.flatMap PlayerBlock.gates) ∧
      ∀ i ∈ blocks.flatMap PlayerBlock.pins, i < fresh + (blocks.flatMap PlayerBlock.gates).length := by
  induction players generalizing fresh with
  | nil => exact ⟨rfl, by intro a b h; change Gate.mul a b ∈ [] at h; simp at h, by simp [playerBlocks, playerOffsets]⟩
  | cons i players ih =>
    let row := playerCircuit g g.actionPairs i fresh
    let next := fresh + playerCircuitWidth g g.actionPairs i
    let tail := playerBlocks g g.actionPairs next players
    have endRow : fresh + row.gates.length = next := congrArg (fresh + ·) (playerCircuit_gateCount ..)
    have advance : fresh ≤ next := Nat.le_add_right ..
    have head := playerCircuit_wiring g ports i fresh (legal i (List.mem_cons_self ..)) sourceReady valid
    have rest := ih next (sourceReady.trans advance) (fun j hj => legal j (List.mem_cons_of_mem _ hj))
    change validGates ports next (tail.flatMap PlayerBlock.gates) = true ∧ LinearBlock next (tail.flatMap PlayerBlock.gates) ∧
      ∀ j ∈ tail.flatMap PlayerBlock.pins, j < next + (tail.flatMap PlayerBlock.gates).length at rest
    change validGates ports fresh (row.gates ++ tail.flatMap PlayerBlock.gates) = true ∧
      LinearBlock fresh (row.gates ++ tail.flatMap PlayerBlock.gates) ∧
      ∀ j ∈ row.pins ++ tail.flatMap PlayerBlock.pins, j < fresh + (row.gates ++ tail.flatMap PlayerBlock.gates).length
    refine ⟨?_, head.linear.append (endRow.symm ▸ rest.2.1), ?_⟩
    · rw [validGates_append, endRow, head.valid, rest.1]
      rfl
    · intro j member
      rw [List.length_append, ← Nat.add_assoc, endRow]
      rcases List.mem_append.mp member with current | later
      · have h := head.bound j current
        rw [endRow] at h
        exact h.trans_le (Nat.le_add_right ..)
      · exact rest.2.2 j later

theorem gameCircuit_inputCount (g : Game) : (gameCircuit g).inputs.length = g.actionPairs.length := by
  simp only [gameCircuit, circuitWithPlayers, List.length_replicate]

private theorem actionPairs_length_le (g : Game) : g.actionPairs.length ≤ (g.encodedSize + 1)^2 := by
  let n := g.encodedSize + 1
  have width (players : List Nat) :
      (players.flatMap fun i => (List.range (g.actionCount i)).map (i, ·)).length ≤ players.length * n := by
    induction players with
    | nil => simp
    | cons i tail ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have count : g.actionCount i ≤ n := (g.actionCount_le_size i).trans (Nat.le_succ _)
      omega
  have players : g.actions.length ≤ n := g.players_le_size.trans (Nat.le_succ _)
  calc
    g.actionPairs.length ≤ g.actions.length * n := by
      simpa only [Game.actionPairs, List.length_range] using width (List.range g.actions.length)
    _ ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n players

private theorem gameCircuit_gateCount_le (g : Game) : (gameCircuit g).gates.length ≤ 14 * (g.encodedSize + 1)^4 := by
  let n := g.encodedSize + 1
  have width (players : List Nat) (fresh : Nat) :
      ((playerBlocks g g.actionPairs fresh players).flatMap PlayerBlock.gates).length ≤ players.length * (13 * n^3) := by
    induction players generalizing fresh with
    | nil => simp [playerBlocks, playerOffsets]
    | cons i tail ih =>
      simp only [blocks_cons, List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have head := playerCircuit_gateCount_le g g.actionPairs i fresh
      change (playerCircuit g g.actionPairs i fresh).gates.length ≤ 13 * n^3 at head
      have tail := ih (fresh + playerCircuitWidth g g.actionPairs i)
      omega
  have players : (List.range g.actions.length).length ≤ n := by
    simpa only [List.length_range] using g.players_le_size.trans (Nat.le_succ _)
  have parts := (width _ g.actionPairs.length).trans (Nat.mul_le_mul_right (13 * n^3) players)
  rw [show n * (13 * n^3) = 13 * n^4 by ring] at parts
  have inputs := (actionPairs_length_le g).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (show 2 ≤ 4 by decide))
  change g.actionPairs.length ≤ n^4 at inputs
  simp only [gameCircuit, circuitWithPlayers, List.length_append, List.length_map, List.length_range]
  change g.actionPairs.length + _ ≤ 14 * n^4
  omega

private theorem gameCircuit_literal_le (g : Game) (valid : g.valid = true) {q : Rational}
    (member : Gate.constant q ∈ (gameCircuit g).gates) : q.encodedLength ≤ 10 * (g.encodedSize + 1) := by
  have bound (players : List Nat) (fresh : Nat) (space : g.actionPairs.length ≤ fresh)
      (legal : ∀ i ∈ players, i < g.actions.length)
      (member : Gate.constant q ∈ (playerBlocks g g.actionPairs fresh players).flatMap PlayerBlock.gates) :
      q.encodedLength ≤ 10 * (g.encodedSize + 1) := by
    induction players generalizing fresh with
    | nil => simp [playerBlocks, playerOffsets] at member
    | cons i tail ih =>
      simp only [blocks_cons, List.flatMap_cons] at member
      rcases List.mem_append.mp member with head | tail
      · exact playerCircuit_literal_le g i fresh (legal i (List.mem_cons_self ..)) space valid head
      · exact ih _ (space.trans (Nat.le_add_right ..)) (fun j hj => legal j (List.mem_cons_of_mem _ hj)) tail
  rcases List.mem_append.mp member with input | player
  · obtain ⟨i, _, eq⟩ := List.mem_map.mp input
    cases eq
  · exact bound (List.range g.actions.length) g.actionPairs.length (Nat.le_refl _)
      (fun _ h => List.mem_range.mp h) player

theorem gameCircuit_square (g : Game) : (gameCircuit g).inputs.length = (gameCircuit g).outputs.length := by
  simp only [gameCircuit, circuitWithPlayers, List.length_replicate, playerBank_length, Game.actionPairs]

theorem gameCircuit_valid (g : Game) (valid : g.valid = true) :
    (gameCircuit g).valid = true ∧ LinearBlock 0 (gameCircuit g).gates := by
  let n := g.actionPairs.length
  let inputs := (List.range n).map Gate.input
  let blocks := playerBlocks g g.actionPairs n (List.range g.actions.length)
  let gates := blocks.flatMap PlayerBlock.gates
  have bank := playerBank_valid g n n (List.range g.actions.length) (Nat.le_refl _)
    (fun _ member => List.mem_range.mp member) valid
  have inputValid : validGates n 0 inputs = true := inputGates_valid _ _ _ (fun _ => List.mem_range.mp)
  have inputLinear : LinearBlock 0 inputs := inputGates_linear 0 (List.range n)
  have next : 0 + inputs.length = n := by simp only [inputs, List.length_map, List.length_range, Nat.zero_add]
  rw [Circuit.valid, gameCircuit_inputCount]
  change (validGates n 0 (inputs ++ gates) && (blocks.flatMap PlayerBlock.pins).all
    (fun i => i < (inputs ++ gates).length)) = true ∧ LinearBlock 0 (inputs ++ gates)
  refine ⟨?_, inputLinear.append (next.symm ▸ bank.2.1)⟩
  rw [Bool.and_eq_true, validGates_append, next, Bool.and_eq_true]
  refine ⟨⟨inputValid, bank.1⟩, ?_⟩
  simp only [List.all_eq_true, decide_eq_true_eq, List.length_append]
  intro i hi
  simpa only [inputs, List.length_map, List.length_range] using bank.2.2 i hi

/-- The read order of the circuit's outputs agrees with the order of the
original player/action coordinates. -/
theorem gameCircuit_evaluated (g : Game) (ports values : Nat → Rat)
    (evaluated : Evaluated ports values 0 (gameCircuit g).gates) :
    let p := fun i a => values (g.actionWire i a)
    (gameCircuit g).outputs.map values = g.actionPairs.map fun (i, a) => g.projectedUpdate p i a := by
  let n := g.actionPairs.length
  let p := fun i a => values (g.actionWire i a)
  have bank (first : Nat) (players : List Nat)
      (steps : Evaluated ports values first ((playerBlocks g g.actionPairs first players).flatMap PlayerBlock.gates)) :
      ((playerBlocks g g.actionPairs first players).flatMap PlayerBlock.pins).map values =
        players.flatMap (fun i => (List.range (g.actionCount i)).map (g.projectedUpdate p i)) := by
    induction players generalizing first with
    | nil => rfl
    | cons i players ih =>
      let row := playerCircuit g g.actionPairs i first
      let next := first + playerCircuitWidth g g.actionPairs i
      let tail := playerBlocks g g.actionPairs next players
      change Evaluated ports values first (row.gates ++ tail.flatMap PlayerBlock.gates) at steps
      have endRow : first + row.gates.length = next := congrArg (first + ·) (playerCircuit_gateCount ..)
      obtain ⟨head, rest⟩ := steps.append
      have valuesHere : row.pins.map values = (List.range (g.actionCount i)).map (g.projectedUpdate p i) := by
        have count : row.pins.length = g.actionCount i := playerCircuit_pinCount ..
        apply List.ext_getElem
        · simp only [count, List.length_map, List.length_range]
        · intro j hj _
          have bound : j < row.pins.length := by simpa only [List.length_map] using hj
          have fits : j < g.actionCount i := count ▸ bound
          have step := playerCircuit_correct g g.actionPairs ports values i first j fits head
          simpa only [row, List.getElem?_eq_getElem bound, Option.getD_some, List.getElem_map,
            List.getElem_range, p, Game.actionWire] using step
      change (row.pins ++ tail.flatMap PlayerBlock.pins).map values = _
      rw [endRow] at rest
      rw [List.map_append, valuesHere, ih next rest, List.flatMap_cons]
  let input := (List.range n).map Gate.input
  change Evaluated ports values 0 (input ++ (playerBlocks g g.actionPairs n (List.range g.actions.length)).flatMap
    PlayerBlock.gates) at evaluated
  have next : 0 + input.length = n := by simp only [input, List.length_map, List.length_range, Nat.zero_add]
  have read := bank n (List.range g.actions.length) (next ▸ evaluated.append.2)
  change ((playerBlocks g g.actionPairs n (List.range g.actions.length)).flatMap PlayerBlock.pins).map values =
    g.actionPairs.map (fun (i, a) => g.projectedUpdate p i a)
  rw [read]
  simp only [Game.actionPairs, List.map_flatMap, List.map_map, Function.comp_def]

theorem gameCircuit_inputs_evaluated (g : Game) (ports values : Nat → Rat) (evaluated : Evaluated ports values 0 (gameCircuit g).gates)
    {i : Nat} (hi : i < g.actionPairs.length) : values i = ports i := by
  let input := (List.range g.actionPairs.length).map Gate.input
  let blocks := playerBlocks g g.actionPairs g.actionPairs.length (List.range g.actions.length)
  change Evaluated ports values 0 (input ++ blocks.flatMap PlayerBlock.gates) at evaluated
  have inside : i < input.length := by simpa only [input, List.length_map, List.length_range] using hi
  simpa only [Nat.zero_add, input, List.getElem_map, List.getElem_range, Gate.eval] using evaluated.append.1 i inside

def buildLinearFixpoint (g : Game) : LinearFixpoint.Instance :=
  let circuit := gameCircuit g
  ⟨circuit, LinearFixpoint.computeLinearWeights circuit⟩

theorem buildLinearFixpoint_valid (g : Game) (valid : g.valid = true) : (buildLinearFixpoint g).valid = true := by
  have circuit := gameCircuit_valid g valid
  have linear := LinearFixpoint.linearGates_of_block _ circuit.2
  change (LinearFixpoint.Instance.mk (gameCircuit g) (LinearFixpoint.computeLinearWeights (gameCircuit g))).valid = true
  rw [LinearFixpoint.computeLinearWeights_eq _ circuit.1 linear]
  exact LinearFixpoint.valid_evaluatedWeights _ circuit.1 (gameCircuit_square g) linear

theorem buildLinearFixpoint_size (g : Game) (valid : g.valid = true) :
    (buildLinearFixpoint g).sizeMeasure ≤ 512 * (g.encodedSize + 1)^5 := by
  let n := g.encodedSize + 1
  have positive : 0 < n := Nat.zero_lt_succ _
  have literal := (gameCircuit g).measure_le_of_literal_bound (10 * n) (fun _ h => gameCircuit_literal_le g valid h)
  have gates : (gameCircuit g).gates.length ≤ 14 * n^4 := gameCircuit_gateCount_le g
  have measure := literal.trans (Nat.mul_le_mul gates (show 1 + 10 * n ≤ 11 * n by omega))
  rw [show (14 * n^4) * (11 * n) = 154 * n^5 by ring] at measure
  have inputs : (gameCircuit g).inputs.length ≤ n^5 := by
    rw [gameCircuit_inputCount]
    exact (actionPairs_length_le g).trans (Nat.pow_le_pow_right positive (show 2 ≤ 5 by decide))
  have one := Nat.one_le_pow 5 n positive
  change (gameCircuit g).measure + (gameCircuit g).inputs.length + 1 ≤ 512 * n^5
  omega

ptime_compile buildLinearFixpoint

end TFNP.Polymatrix
