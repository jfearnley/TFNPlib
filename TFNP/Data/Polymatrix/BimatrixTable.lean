import TFNP.Data.Polymatrix.Profiles

/-!
# Bimatrix payoff tables indexed by action labels

A table description indexes each player's payoffs by its own action
first, as in the stored game. When the label lists have no duplicates,
indexed equilibrium conditions transfer to strategies on labels.
-/

namespace TFNP.Polymatrix

def tableGame {α β : Type} (left : List α) (right : List β)
    (a : α → β → Rational) (b : β → α → Rational) : Game :=
  ⟨[left.map fun _ => (), right.map fun _ => ()],
    [⟨0, 1, left.map fun i => right.map (a i), right.map fun j => left.map (b j)⟩]⟩

def tablePayoff {α : Type} (opponent : List α) (prob : α → Rat) (f : α → Rational) : Rat :=
  (opponent.map (fun j => prob j * (f j).toRat)).sum

structure TableEquilibrium {α β : Type} (left : List α) (right : List β)
    (a : α → β → Rational) (b : β → α → Rational) (ε : Rat)
    (x : α → Rat) (y : β → Rat) : Prop where
  leftNonnegative : ∀ i ∈ left, 0 ≤ x i
  rightNonnegative : ∀ j ∈ right, 0 ≤ y j
  leftSum : (left.map x).sum = 1
  rightSum : (right.map y).sum = 1
  leftDeviation : ∀ i ∈ left, ∀ i' ∈ left, 0 < x i →
    tablePayoff right y (a i') - tablePayoff right y (a i) ≤ ε
  rightDeviation : ∀ j ∈ right, ∀ j' ∈ right, 0 < y j →
    tablePayoff left x (b j') - tablePayoff left x (b j) ≤ ε

theorem table_entry {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (i j : Nat) (hi : i < rs.length) (hj : j < cs.length) :
    PayoffMatrix.entry (rs.map fun r => cs.map (f r)) i j = f rs[i] cs[j] := by
  simp only [PayoffMatrix.entry, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]

theorem table_row {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (i : Nat) (hi : i < rs.length) :
    ((List.range cs.length).map (PayoffMatrix.entry (rs.map fun r => cs.map (f r)) i)) =
      cs.map (f rs[i]) := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    have h : j < cs.length := by simpa only [List.length_map, List.length_range] using hj
    simp only [List.getElem_map, List.getElem_range, table_entry _ _ _ i j hi h]

theorem table_column {α β : Type} (rs : List α) (cs : List β) (f : α → β → Rational)
    (j : Nat) (hj : j < cs.length) :
    ((List.range rs.length).map fun i => PayoffMatrix.entry (rs.map fun r => cs.map (f r)) i j) =
      rs.map (fun r => f r cs[j]) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have h : i < rs.length := by simpa only [List.length_map, List.length_range] using hi
    simp only [List.getElem_map, List.getElem_range, table_entry _ _ _ i j h hj]

theorem map_tableIndex {α β : Type} [BEq α] [LawfulBEq α] (ls : List α) (p : Nat → β)
    (unique : ls.Nodup) :
    ls.map (fun a => p (ls.idxOf a)) = (List.range ls.length).map p := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < ls.length := by simpa only [List.length_map] using hi
    simp only [List.getElem_map, List.getElem_range, unique.idxOf_getElem i hi']

private theorem expected_table {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (rs : List α) (cs : List β) (f : α → β → Rational) (p : Nat → Rat)
    (unique : cs.Nodup) {a : α} (ha : a ∈ rs) :
    PayoffMatrix.expected (rs.map fun r => cs.map (f r)) (rs.idxOf a) cs.length p =
      tablePayoff cs (fun j => p (cs.idxOf j)) (f a) := by
  have i := List.idxOf_lt_length_of_mem ha
  unfold PayoffMatrix.expected tablePayoff
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro j hj _
    have hj' : j < cs.length := by simpa only [List.length_map, List.length_range] using hj
    simp only [List.getElem_map, List.getElem_range, unique.idxOf_getElem j hj',
      table_entry _ _ _ _ j i hj', List.getElem_idxOf]

private theorem tableGame_leftPayoff {α β : Type} (left : List α) (right : List β)
    (a : α → β → Rational) (b : β → α → Rational) (p : Nat → Nat → Rat) (i : Nat) :
    (tableGame left right a b).actionPayoff p 0 i =
      PayoffMatrix.expected (left.map fun r => right.map (a r)) i right.length (p 1) := by
  simp [tableGame, Game.actionPayoff, Edge.actionPayoff, Game.actionCount]

private theorem tableGame_rightPayoff {α β : Type} (left : List α) (right : List β)
    (a : α → β → Rational) (b : β → α → Rational) (p : Nat → Nat → Rat) (j : Nat) :
    (tableGame left right a b).actionPayoff p 1 j =
      PayoffMatrix.expected (right.map fun r => left.map (b r)) j left.length (p 0) := by
  simp [tableGame, Game.actionPayoff, Edge.actionPayoff, Game.actionCount]

theorem tableGame_equilibrium {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (left : List α) (right : List β) (a : α → β → Rational) (b : β → α → Rational)
    (hl : left.Nodup) (hr : right.Nodup) (ε : Rat) (p : Nat → Nat → Rat)
    (mixed : (tableGame left right a b).MixedProfile p)
    (supported : (tableGame left right a b).WellSupported ε p) :
    TableEquilibrium left right a b ε (fun i => p 0 (left.idxOf i)) (fun j => p 1 (right.idxOf j)) := by
  let actionGame := tableGame left right a b
  have leftCount : actionGame.actionCount 0 = left.length := by simp [actionGame, tableGame, Game.actionCount]
  have rightCount : actionGame.actionCount 1 = right.length := by simp [actionGame, tableGame, Game.actionCount]
  have h0 : 0 < actionGame.actions.length := by change 0 < 2; decide
  have h1 : 1 < actionGame.actions.length := by change 1 < 2; decide
  obtain ⟨leftNonnegative, leftSum⟩ := mixed 0 h0
  obtain ⟨rightNonnegative, rightSum⟩ := mixed 1 h1
  rw [leftCount] at leftNonnegative leftSum
  rw [rightCount] at rightNonnegative rightSum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i hi => leftNonnegative _ (List.idxOf_lt_length_of_mem hi)
  · exact fun j hj => rightNonnegative _ (List.idxOf_lt_length_of_mem hj)
  · rwa [map_tableIndex _ _ hl]
  · rwa [map_tableIndex _ _ hr]
  · intro i hi j hj played
    have diff := supported 0 h0 (left.idxOf i)
      (by rw [leftCount]; exact List.idxOf_lt_length_of_mem hi)
      (left.idxOf j) (by rw [leftCount]; exact List.idxOf_lt_length_of_mem hj) played
    rw [tableGame_leftPayoff, tableGame_leftPayoff, expected_table _ _ _ _ hr hj,
      expected_table _ _ _ _ hr hi] at diff
    exact diff
  · intro i hi j hj played
    have diff := supported 1 h1 (right.idxOf i)
      (by rw [rightCount]; exact List.idxOf_lt_length_of_mem hi)
      (right.idxOf j) (by rw [rightCount]; exact List.idxOf_lt_length_of_mem hj) played
    rw [tableGame_rightPayoff, tableGame_rightPayoff, expected_table _ _ _ _ hl hj,
      expected_table _ _ _ _ hl hi] at diff
    exact diff

end TFNP.Polymatrix
