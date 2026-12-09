import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.PlayerScores
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.ProjectionCircuit
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.Update

/-! # A circuit for one player's projected payoff update -/

namespace TFNP.Polymatrix

open RationalCircuit PTime.Encoding

structure PlayerBlock where
  gates : List Gate
  pins : List Nat
  deriving Repr, DecidableEq, BinaryEncoding

def playerCircuit (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat) : PlayerBlock :=
  let scores := playerScorePins g coordinates player fresh
  let sorted := sortNetwork (fresh + playerScoreWidth g coordinates player, scores)
  ⟨playerScoreGates g coordinates player fresh ++
      (sorted.gates ++ projectionGates sorted.next sorted.pins scores),
    projectionPins sorted.next sorted.pins scores⟩

def playerCircuitWidth (g : Game) (coordinates : List (Nat × Nat)) (player : Nat) : Nat :=
  let count := g.actionCount player
  playerScoreWidth g coordinates player + count * (count - 1) + (2 + 5 * count + 2 * count)

theorem playerCircuit_gateCount (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat) :
    (playerCircuit g coordinates player fresh).gates.length = playerCircuitWidth g coordinates player := by
  simp only [playerCircuit, List.length_append, playerScoreGates_length, sortNetwork_gateCount,
    projectionGates_length, sortNetwork_pinCount, playerScorePins_length, playerCircuitWidth, Nat.add_assoc]

theorem playerCircuit_pinCount (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat) :
    (playerCircuit g coordinates player fresh).pins.length = g.actionCount player := by
  simp only [playerCircuit, projectionPins_length, playerScorePins_length]

theorem playerCircuit_gateCount_le (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat) :
    (playerCircuit g coordinates player fresh).gates.length ≤ 13 * (g.encodedSize + 1)^3 := by
  let n := g.encodedSize + 1
  have positive : 0 < n := Nat.zero_lt_succ _
  have one : 1 ≤ n^3 := Nat.one_le_pow _ _ positive
  have count : g.actionCount player ≤ n := (g.actionCount_le_size player).trans (Nat.le_succ _)
  have scores := playerScoreWidth_le g coordinates player
  have lines : g.actionCount player ≤ n^3 := count.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right positive (show 1 ≤ 3 by decide))
  have comparisons : g.actionCount player * (g.actionCount player - 1) ≤ n^3 := by
    have smaller : g.actionCount player - 1 ≤ n := (Nat.sub_le _ _).trans count
    have squared : g.actionCount player * (g.actionCount player - 1) ≤ n^2 := by
      simpa only [pow_two] using Nat.mul_le_mul count smaller
    exact squared.trans (Nat.pow_le_pow_right positive (show 2 ≤ 3 by decide))
  rw [playerCircuit_gateCount, playerCircuitWidth]
  change playerScoreWidth g coordinates player + g.actionCount player * (g.actionCount player - 1) +
    (2 + 5 * g.actionCount player + 2 * g.actionCount player) ≤ 13 * n^3
  change playerScoreWidth g coordinates player ≤ 3 * n^3 at scores
  omega

theorem playerCircuit_literal_le (g : Game) (player fresh : Nat) (legal : player < g.actions.length)
    (space : g.actionPairs.length ≤ fresh) (valid : g.valid = true) {q : Rational}
    (member : Gate.constant q ∈ (playerCircuit g g.actionPairs player fresh).gates) :
    q.encodedLength ≤ 10 * (g.encodedSize + 1) := by
  let original := playerScorePins g g.actionPairs player fresh
  let sortStart := fresh + playerScoreWidth g g.actionPairs player
  let sorted := sortNetwork (sortStart, original)
  change Gate.constant q ∈ playerScoreGates g g.actionPairs player fresh ++
    (sorted.gates ++ projectionGates sorted.next sorted.pins original) at member
  rcases List.mem_append.mp member with score | after
  · have size := playerScoreGates_literal_le g g.actionPairs player fresh valid score
    omega
  · rcases List.mem_append.mp after with sort | project
    · have ready := playerScorePins_bound g player fresh legal space
      obtain ⟨i, j, h⟩ := (sortNetwork_wiring g.actionPairs.length sortStart original ready).comparisons _ sort
      rcases h with eq | eq <;> cases eq
    · have size := projectionGates_literal_le sorted.next sorted.pins original project
      change q.encodedLength ≤ 8 + 2 * (sortNetwork (sortStart, original)).pins.length at size
      rw [sortNetwork_pinCount, playerScorePins_length] at size
      have count := g.actionCount_le_size player
      omega

structure PlayerBlock.Wiring (ports fresh : Nat) (block : PlayerBlock) : Prop where
  valid : validGates ports fresh block.gates = true
  linear : LinearBlock fresh block.gates
  bound : ∀ i ∈ block.pins, i < fresh + block.gates.length

theorem playerCircuit_wiring (g : Game) (ports player fresh : Nat) (legal : player < g.actions.length)
    (space : g.actionPairs.length ≤ fresh) (valid : g.valid = true) :
    PlayerBlock.Wiring ports fresh (playerCircuit g g.actionPairs player fresh) := by
  let original := playerScorePins g g.actionPairs player fresh
  let first := playerScoreGates g g.actionPairs player fresh
  let sortStart := fresh + playerScoreWidth g g.actionPairs player
  let sorted := sortNetwork (sortStart, original)
  let last := projectionGates sorted.next sorted.pins original
  have unroll : playerCircuit g g.actionPairs player fresh =
      ⟨first ++ (sorted.gates ++ last), projectionPins sorted.next sorted.pins original⟩ := rfl
  have firstEnd : fresh + first.length = sortStart := congrArg (fresh + ·) (playerScoreGates_length ..)
  have sortEnd : sortStart + sorted.gates.length = sorted.next := (sortNetwork_next _ _).symm
  have originalReady : ∀ i ∈ original, i < sortStart := playerScorePins_bound g player fresh legal space
  have sortedReady := sortNetwork_wiring ports sortStart original originalReady
  have sortAdvances : sortStart ≤ sorted.next := by rw [← sortEnd]; exact Nat.le_add_right ..
  have lastReady : validGates ports sorted.next last = true :=
    projectionGates_valid _ _ _ _ sortedReady.bound (fun i hi => (originalReady i hi).trans_le sortAdvances)
  have earlyValid := playerScoreGates_valid g ports player fresh legal space valid
  have earlyLinear := playerScoreGates_linear g g.actionPairs player fresh
  have sortLinear : LinearBlock sortStart sorted.gates := by
    intro a b hm
    obtain ⟨x, y, matchGate⟩ := sortedReady.comparisons _ hm
    rcases matchGate with impossible | impossible <;> cases impossible
  have lastLinear : LinearBlock sorted.next last := by
    intro a b hm
    exact Or.inr (projectionGates_mul_literal _ _ _ hm)
  rw [unroll]
  refine ⟨?_, ?_, ?_⟩
  · rw [validGates_append, firstEnd, validGates_append, sortEnd, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨earlyValid, sortedReady.valid, lastReady⟩
  · have post : LinearBlock (sortStart + sorted.gates.length) last := sortEnd.symm ▸ lastLinear
    have combined := sortLinear.append post
    exact earlyLinear.append (firstEnd.symm ▸ combined)
  · intro w hw
    have ready := (projectionPins_bounded sorted.next sorted.pins original w hw).2
    have final : fresh + (first ++ (sorted.gates ++ last)).length = sorted.next + last.length := by
      simp only [List.length_append, ← Nat.add_assoc, firstEnd, sortEnd]
    rwa [← final] at ready

theorem playerCircuit_correct (g : Game) (coordinates : List (Nat × Nat)) (ports values : Nat → Rat)
    (player fresh action : Nat) (ha : action < g.actionCount player)
    (eval : Evaluated ports values fresh (playerCircuit g coordinates player fresh).gates) :
    let p := fun i a => values (coordinates.idxOf (i, a))
    values ((playerCircuit g coordinates player fresh).pins[action]?.getD 0) = g.projectedUpdate p player action := by
  let original := playerScorePins g coordinates player fresh
  let first := playerScoreGates g coordinates player fresh
  let sortStart := fresh + playerScoreWidth g coordinates player
  let sorted := sortNetwork (sortStart, original)
  let last := projectionGates sorted.next sorted.pins original
  let p := fun i a => values (coordinates.idxOf (i, a))
  change Evaluated ports values fresh (first ++ (sorted.gates ++ last)) at eval
  obtain ⟨scoreEval, after⟩ := eval.append
  have firstEnd : fresh + first.length = sortStart := congrArg (fresh + ·) (playerScoreGates_length ..)
  rw [firstEnd] at after
  obtain ⟨sortEval, projEval⟩ := after.append
  rw [← sortNetwork_next sortStart original] at projEval
  have scores := playerScoreGates_correct g coordinates ports values player fresh scoreEval
  obtain ⟨orderedPerm, ordered⟩ := sortNetwork_correct ports values sortStart original sortEval
  have nonempty : sorted.pins ≠ [] := by
    have length := sortNetwork_pinCount sortStart original
    have width : original.length = g.actionCount player := playerScorePins_length ..
    exact List.length_pos_iff.mp (length.symm ▸ (width.symm ▸ (Nat.zero_lt_of_lt ha)))
  have projected := projectionGates_correct ports values sorted.next sorted.pins original projEval nonempty
  have width : action < (projectionPins sorted.next sorted.pins original).length := by
    rw [projectionPins_length, playerScorePins_length]
    exact ha
  have atPort := congrArg (fun row : List Rat => row[action]?.getD 0) projected
  simp only [List.getElem?_map, List.getElem?_eq_getElem width, Option.map_some, Option.getD_some] at atPort
  rw [scores] at orderedPerm atPort
  change values ((projectionPins sorted.next sorted.pins original)[action]?.getD 0) = g.projectedUpdate p player action
  rw [List.getElem?_eq_getElem width, Option.getD_some, atPort]
  exact g.projectedUpdate_with_sort p player action (sorted.pins.map values) orderedPerm ordered

end TFNP.Polymatrix
