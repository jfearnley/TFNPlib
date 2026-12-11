import TFNP.Reductions.RePolymatrixToReBimatrix.ProfileIndices

/-!
# Expected payoffs in the constructed bimatrix game

A primary action collects its weighted polymatrix payoff and one cyclic
payment. A secondary action collects only the cyclic payment. Both players
use the same equations with their respective offsets.
-/

namespace TFNP.RePolymatrixToReBimatrix

open Polymatrix
open RestrictedPolymatrixWSNE (GameData)
open scoped BigOperators

def payoffOffset (n : Nat) (player : Bool) : Nat := if player then n else n + 1

def actionPayoffAt (x : GameData) (p : Nat → Nat → Rat) (player : Bool) (a : Move) : Rat :=
  (buildGame x).actionPayoff p player.toNat (movePosition (sideSize x) a)

def primaryMatrix (x : GameData) (player : Bool) (i j : Nat) : Matrix₂ :=
  matrixBetween x.game.edges (side x player)[i]? (side x (!player))[j]?

def primaryContribution (n : Nat) (q : Nat → Rat) (m : Matrix₂) (a : Bool) (j : Nat) : Rat :=
  q (movePosition n (.primary j false)) * (m.entry a false).toRat +
    q (movePosition n (.primary j true)) * (m.entry a true).toRat

theorem movePosition_lt {n : Nat} {a : Move} (inside : a ∈ moves n) :
    movePosition n a < moveCount n := by
  have position := move_at_position n a inside
  rw [← moves_length]
  exact (List.getElem?_eq_some_iff.mp position).choose

private theorem move_at_getElem {n : Nat} {a : Move} (inside : a ∈ moves n) :
    (moves n)[movePosition n a]'(by rw [moves_length]; exact movePosition_lt inside) = a :=
  Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (move_at_position n a inside))

theorem actionPayoffAt_eq_expected (x : GameData) (p : Nat → Nat → Rat) (player : Bool) (a : Move) :
    actionPayoffAt x p player a =
      PayoffMatrix.expected
        (payoffMatrix (sideSize x) (payoffOffset (sideSize x) player)
          (side x player) (side x (!player)) x.game.edges)
        (movePosition (sideSize x) a) (moveCount (sideSize x)) (p (!player).toNat) := by
  cases player <;> simp [actionPayoffAt, payoffOffset, Game.actionPayoff, Edge.actionPayoff,
    buildGame, Game.actionCount, sideSize]

private theorem weighted_entry (x : GameData) (player : Bool) (q : Nat → Rat)
    (a b : Move) (ha : a ∈ moves (sideSize x)) (hb : b ∈ moves (sideSize x)) :
    q (movePosition (sideSize x) b) *
        ((payoffMatrix (sideSize x) (payoffOffset (sideSize x) player)
          (side x player) (side x (!player)) x.game.edges).entry
          (movePosition (sideSize x) a) (movePosition (sideSize x) b)).toRat =
      q (movePosition (sideSize x) b) *
        (payoff (sideSize x) (payoffOffset (sideSize x) player)
          (side x player) (side x (!player)) x.game.edges a b).toRat := by
  rw [payoffMatrix_entry _ _ _ _ _ _ _ (movePosition_lt ha) (movePosition_lt hb),
    move_at_getElem ha, move_at_getElem hb]

private def indexContribution (x : GameData) (player : Bool) (q : Nat → Rat)
    (a : Move) (j : Nat) : Rat :=
  let n := sideSize x
  let f := fun b => q (movePosition n b) *
    (payoff n (payoffOffset n player) (side x player) (side x (!player)) x.game.edges a b).toRat
  if j < n then f (.primary j false) + f (.primary j true) else f (.secondary j)

private theorem actionPayoffAt_eq_sum (x : GameData) (p : Nat → Nat → Rat)
    (player : Bool) (a : Move) (inside : a ∈ moves (sideSize x)) :
    actionPayoffAt x p player a =
      ∑ j ∈ Finset.range (indexCount (sideSize x)), indexContribution x player (p (!player).toNat) a j := by
  rw [actionPayoffAt_eq_expected]
  unfold PayoffMatrix.expected
  rw [← groupMass_sum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  apply Finset.sum_congr rfl
  intro j hj
  have bound := Finset.mem_range.mp hj
  by_cases primary : j < sideSize x
  · rw [groupMass, ite_eq_left primary, indexContribution, ite_eq_left primary]
    have low := weighted_entry x player (p (!player).toNat) a (.primary j false) inside
      (primary_mem_moves primary false)
    have high := weighted_entry x player (p (!player).toNat) a (.primary j true) inside
      (primary_mem_moves primary true)
    exact congrArg₂ (· + ·) low high
  · rw [groupMass, ite_eq_right primary, indexContribution, ite_eq_right primary]
    exact weighted_entry x player (p (!player).toNat) a (.secondary j) inside
      (secondary_mem_moves (Nat.le_of_not_gt primary) bound)

/-- A secondary action is paid by just the opposing index at the cyclic shift. -/
theorem actionPayoffAt_secondary (x : GameData) (p : Nat → Nat → Rat) (player : Bool) {i : Nat}
    (lo : sideSize x ≤ i) (hi : i < indexCount (sideSize x)) :
    let n := sideSize x
    let j := shiftIndex n (payoffOffset n player) i
    actionPayoffAt x p player (.secondary i) =
      (if j < n then 8 else 1) * groupMass n (p (!player).toNat) j := by
  dsimp only
  let n := sideSize x
  let j := shiftIndex n (payoffOffset n player) i
  change _ = (if j < n then 8 else 1) * groupMass n _ j
  rw [actionPayoffAt_eq_sum _ _ _ _ (secondary_mem_moves lo hi)]
  rw [Finset.sum_eq_single j]
  · by_cases primary : j < n
    · simp only [indexContribution, ← show n = sideSize x from rfl, primary, ite_true, payoff,
        secondaryPayoff, Move.index, ← show j = shiftIndex n (payoffOffset n player) i from rfl,
        beq_self_eq_true, groupMass, movePosition, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
      have eight : ReBimatrix.eight.toRat = 8 := by norm_num [ReBimatrix.eight, Rational.toRat_eq_div]
      rw [eight]
      ring
    · simp only [indexContribution, ← show n = sideSize x from rfl, primary, ite_false, payoff,
        secondaryPayoff, Move.index, ← show j = shiftIndex n (payoffOffset n player) i from rfl,
        beq_self_eq_true, ite_true, groupMass, movePosition, Rational.toRat_one, mul_one, one_mul]
  · intro k _ distinct
    have unequal : (k == j) = false := beq_eq_false_iff_ne.mpr distinct
    by_cases primary : k < n <;>
      simp [indexContribution, ← show n = sideSize x from rfl, primary, payoff, secondaryPayoff,
        Move.index, ← show j = shiftIndex n (payoffOffset n player) i from rfl, unequal]
  · intro missing
    exact (missing (Finset.mem_range.mpr (shiftIndex_in_range ..))).elim

/-- The cyclic payment of a primary action depends only on its index,
so it cancels when comparing the two actions in the primary pair. -/
theorem actionPayoffAt_primary (x : GameData) (p : Nat → Nat → Rat) (player : Bool)
    {i : Nat} (inside : i < sideSize x) (a : Bool) :
    let n := sideSize x
    let q := p (!player).toNat
    let j := shiftIndex n (payoffOffset n player) i
    actionPayoffAt x p player (.primary i a) =
      (∑ k ∈ Finset.range n, primaryContribution n q (primaryMatrix x player i k) a k) +
        groupMass n q j := by
  dsimp only
  let n := sideSize x
  let j := shiftIndex n (payoffOffset n player) i
  have sec : n ≤ j := primary_shifts_to_secondary n _ i
    (by cases player <;> simp [payoffOffset])
    (by cases player <;> simp [payoffOffset])
    inside
  let q := p (!player).toNat
  rw [actionPayoffAt_eq_sum _ _ _ _ (primary_mem_moves inside a)]
  have perIndex (k : Nat) :
      indexContribution x player q (.primary i a) k =
        (if k < n then primaryContribution n q (primaryMatrix x player i k) a k else 0) +
          (if k = j then groupMass n q j else 0) := by
    by_cases primary : k < n
    · have other : k ≠ j := by omega
      simp [indexContribution, ← show n = sideSize x from rfl, primary, other, payoff,
        primaryContribution, primaryMatrix]
    · by_cases same : k = j
      · subst k
        simp [indexContribution, ← show n = sideSize x from rfl, Nat.not_lt.mpr sec, payoff,
          secondaryPayoff, Move.index, ← show j = shiftIndex n (payoffOffset n player) i from rfl,
          movePosition, groupMass]
      · simp [indexContribution, ← show n = sideSize x from rfl, primary, payoff,
          secondaryPayoff, Move.index, ← show j = shiftIndex n (payoffOffset n player) i from rfl, same]
  change (∑ k ∈ Finset.range (indexCount n), indexContribution x player q (.primary i a) k) =
    (∑ k ∈ Finset.range n, primaryContribution n q (primaryMatrix x player i k) a k) + groupMass n q j
  simp_rw [perIndex, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' (Finset.range _) j]
  have jInside : j < indexCount n := shiftIndex_in_range ..
  simp only [Finset.mem_range, jInside, ite_true]
  have filterEq : (Finset.range (indexCount n)).filter (· < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    unfold indexCount
    omega
  rw [← Finset.sum_filter, filterEq]

end TFNP.RePolymatrixToReBimatrix
