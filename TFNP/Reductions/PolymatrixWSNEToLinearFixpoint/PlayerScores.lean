import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.Payoffs

/-! # Computing all pure-action scores for one player -/

namespace TFNP.Polymatrix

open RationalCircuit

private def scoreStride (g : Game) (coordinates : List (Nat × Nat)) (player : Nat) : Nat :=
  3 * (g.payoffTerms coordinates player 0).length

def playerScoreWidth (g : Game) (coordinates : List (Nat × Nat)) (player : Nat) : Nat :=
  scoreStride g coordinates player * g.actionCount player

private def actionScoreGates (g : Game) (coordinates : List (Nat × Nat)) (player fresh action : Nat) : List Gate :=
  scoreGates (fresh + scoreStride g coordinates player * action) (coordinates.idxOf (player, action))
    (g.payoffTerms coordinates player action)

def playerScoreGates (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat) : List Gate :=
  let stride := scoreStride g coordinates player
  (List.range (g.actionCount player)).flatMap fun action =>
    scoreGates (fresh + stride * action) (coordinates.idxOf (player, action))
      (g.payoffTerms coordinates player action)

/-- Compute the score wires from their addresses without constructing the gates. -/
def playerScorePins (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat) : List Nat :=
  let stride := scoreStride g coordinates player
  (List.range (g.actionCount player)).map fun action =>
    if stride == 0 then coordinates.idxOf (player, action) else fresh + stride * action + stride - 1

private theorem stride_eq (g : Game) (coordinates : List (Nat × Nat)) (player action : Nat) :
    3 * (g.payoffTerms coordinates player action).length = scoreStride g coordinates player := by
  unfold scoreStride
  rw [g.payoffTerms_length_eq coordinates player action 0]

private theorem actionScoreGates_length (g : Game) (coordinates : List (Nat × Nat)) (player fresh action : Nat) :
    (actionScoreGates g coordinates player fresh action).length = scoreStride g coordinates player := by
  exact (scoreGates_length ..).trans (stride_eq ..)

private theorem playerScorePin_eq (g : Game) (coordinates : List (Nat × Nat)) (player fresh action : Nat)
    (ha : action < g.actionCount player) : (playerScorePins g coordinates player fresh)[action]?.getD 0 =
      scorePin (fresh + scoreStride g coordinates player * action) (coordinates.idxOf (player, action))
        (g.payoffTerms coordinates player action) := by
  rw [scorePin_eq, stride_eq]
  simp only [playerScorePins, List.getElem?_map, List.getElem?_range ha, Option.map_some, Option.getD_some]

theorem playerScoreGates_length (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat) :
    (playerScoreGates g coordinates player fresh).length = playerScoreWidth g coordinates player := by
  have size (choices : List Nat) : (choices.flatMap (actionScoreGates g coordinates player fresh)).length =
      scoreStride g coordinates player * choices.length := by
    induction choices with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, actionScoreGates_length, ih, List.length_cons, Nat.mul_succ]
      omega
  exact (size (List.range (g.actionCount player))).trans (by simp only [List.length_range, playerScoreWidth])

theorem playerScorePins_length (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat) :
    (playerScorePins g coordinates player fresh).length = g.actionCount player := by
  simp only [playerScorePins, List.length_map, List.length_range]

theorem playerScoreWidth_le (g : Game) (coordinates : List (Nat × Nat)) (player : Nat) :
    playerScoreWidth g coordinates player ≤ 3 * (g.encodedSize + 1) ^ 3 := by
  let n := g.encodedSize + 1
  have en : g.encodedSize ≤ n := Nat.le_succ _
  have terms := (g.payoffTerms_length_le coordinates player 0).trans (Nat.pow_le_pow_left en 2)
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left 3 terms) ((g.actionCount_le_size player).trans en)
  change playerScoreWidth g coordinates player ≤ 3 * n ^ 3
  rw [show 3 * n ^ 3 = (3 * n ^ 2) * n by ring]
  exact bound

theorem playerScoreGates_literal_le (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat)
    (valid : g.valid = true) {q : Rational} (member : Gate.constant q ∈ playerScoreGates g coordinates player fresh) :
    q.encodedLength ≤ g.encodedSize := by
  obtain ⟨action, ha, occurs⟩ := List.mem_flatMap.mp member
  obtain ⟨term, present, rfl⟩ := scoreGates_literal_member _ _ _ occurs
  exact g.payoffTerms_coeff_le coordinates player action valid (List.mem_range.mp ha) present

theorem playerScorePins_bound (g : Game) (player fresh : Nat) (hp : player < g.actions.length)
    (space : g.actionPairs.length ≤ fresh) : ∀ w ∈ playerScorePins g g.actionPairs player fresh,
      w < fresh + playerScoreWidth g g.actionPairs player := by
  intro w member
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
  have action : i < g.actionCount player := playerScorePins_length .. ▸ hi
  have wherePin := playerScorePin_eq g g.actionPairs player fresh i action
  rw [List.getElem?_eq_getElem hi, Option.getD_some, eq] at wherePin
  have left : g.actionWire player i < fresh + scoreStride g g.actionPairs player * i :=
    (g.actionWire_lt hp action).trans_le (space.trans (Nat.le_add_right ..))
  have source := scorePin_bound (fresh + scoreStride g g.actionPairs player * i) (g.actionWire player i)
    (g.payoffTerms g.actionPairs player i) left
  simp only [Game.actionWire] at source
  rw [← wherePin, scoreGates_length, stride_eq] at source
  rw [playerScoreWidth]
  have bounds := Nat.mul_le_mul_left (scoreStride g g.actionPairs player) (Nat.succ_le_of_lt action)
  rw [Nat.mul_succ] at bounds
  exact source.trans_le (by omega)

theorem playerScoreGates_valid (g : Game) (ports player fresh : Nat) (hp : player < g.actions.length)
    (space : g.actionPairs.length ≤ fresh) (wellFormed : g.valid = true) :
    validGates ports fresh (playerScoreGates g g.actionPairs player fresh) = true := by
  have all := validGates_rangeBlocks (ports := ports) (base := fresh) (stride := scoreStride g g.actionPairs player)
    (first := 0) (count := g.actionCount player) (blocks := actionScoreGates g g.actionPairs player fresh)
    (fun a => actionScoreGates_length g g.actionPairs player fresh a) (by
      intro a ha
      have action : a < g.actionCount player := by simpa only [Nat.zero_add] using (List.mem_range'_1.mp ha).2
      have budget : g.actionPairs.length ≤ fresh + scoreStride g g.actionPairs player * a :=
        space.trans (Nat.le_add_right ..)
      exact scoreGates_valid _ _ _ _ ((g.actionWire_lt hp action).trans_le budget) (fun t ht =>
        let ready := g.payoffTerms_ready player a wellFormed action t ht
        ⟨ready.1, ready.2.trans_le budget⟩))
  change validGates ports fresh ((List.range (g.actionCount player)).flatMap
    (actionScoreGates g g.actionPairs player fresh)) = true
  simpa only [Nat.mul_zero, Nat.add_zero, List.range_eq_range'] using all

theorem playerScoreGates_linear (g : Game) (coordinates : List (Nat × Nat)) (player fresh : Nat) :
    LinearBlock fresh (playerScoreGates g coordinates player fresh) := by
  have all := LinearBlock.rangeBlocks (base := fresh) (stride := scoreStride g coordinates player)
    (first := 0) (count := g.actionCount player) (blocks := actionScoreGates g coordinates player fresh)
    (fun i => actionScoreGates_length g coordinates player fresh i) (by
      intro i _ a b occurs
      exact Or.inl (scoreGates_mul_literal _ _ _ occurs))
  change LinearBlock fresh ((List.range (g.actionCount player)).flatMap (actionScoreGates g coordinates player fresh))
  simpa only [Nat.mul_zero, Nat.add_zero, List.range_eq_range'] using all

theorem playerScoreGates_correct (g : Game) (coordinates : List (Nat × Nat)) (ports values : Nat → Rat)
    (player fresh : Nat) (eval : Evaluated ports values fresh (playerScoreGates g coordinates player fresh)) :
    let p := fun i a => values (coordinates.idxOf (i, a))
    (playerScorePins g coordinates player fresh).map values =
      (List.range (g.actionCount player)).map fun a => p player a + g.actionPayoff p player a := by
  have stage : Evaluated ports values (fresh + scoreStride g coordinates player * 0)
      ((List.range' 0 (g.actionCount player)).flatMap (actionScoreGates g coordinates player fresh)) := by
    change Evaluated ports values fresh ((List.range (g.actionCount player)).flatMap
      (actionScoreGates g coordinates player fresh)) at eval
    simpa only [Nat.mul_zero, Nat.add_zero, List.range_eq_range'] using eval
  have rows := Evaluated.rangeBlocks (fun a => actionScoreGates_length g coordinates player fresh a) stage
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, playerScorePins_length]
  · intro i hi _
    have h : i < g.actionCount player := by simpa only [List.length_map, playerScorePins_length] using hi
    have index : i < (playerScorePins g coordinates player fresh).length := playerScorePins_length .. |>.symm ▸ h
    have pin := playerScorePin_eq g coordinates player fresh i h
    simp only [List.getElem?_eq_getElem index, Option.getD_some] at pin
    rw [List.getElem_map, List.getElem_map, List.getElem_range, pin]
    have localEval := rows i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using h⟩)
    rw [scoreGates_correct ports values _ _ _ localEval, g.payoffTerms_correct]

end TFNP.Polymatrix
