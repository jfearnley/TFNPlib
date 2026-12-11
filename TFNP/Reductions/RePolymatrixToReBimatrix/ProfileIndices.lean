import TFNP.Reductions.RePolymatrixToReBimatrix.Recovery

/-!
# Action positions and aggregate index mass

The two consecutive primary actions over index i have positions 2i and
2i+1. A secondary index i occupies position n+i. Aggregating a
probability distribution over these indices preserves its total mass.
-/

namespace TFNP.RePolymatrixToReBimatrix

def movePosition (n : Nat) : Move → Nat
  | .primary i bit => 2 * i + bit.toNat
  | .secondary i => n + i

private theorem primaryMoves_as_range (n : Nat) :
    primaryMoves n = (List.range (2 * n)).map (fun i => Move.primary (i / 2) (i % 2 == 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [primaryMoves, List.range_succ, List.flatMap_append,
      ← show primaryMoves n = (List.range n).flatMap _ from rfl,
      ih, show 2 * (n + 1) = 2 * n + 2 by omega, List.range_add, List.map_append, List.map_map]
    congr 1
    change [Move.primary n false, Move.primary n true] =
      [Move.primary ((2 * n + 0) / 2) ((2 * n + 0) % 2 == 1),
        Move.primary ((2 * n + 1) / 2) ((2 * n + 1) % 2 == 1)]
    have d1 : (2 * n + 1) / 2 = n := by omega
    have m1 : (2 * n + 1) % 2 = 1 := by omega
    simp [d1, m1]

theorem move_at_position (n : Nat) (a : Move) (inside : a ∈ moves n) :
    (moves n)[movePosition n a]? = some a := by
  cases a with
  | primary i bit =>
    have h := primary_of_mem_moves inside
    have bitBound : bit.toNat ≤ 1 := by cases bit <;> decide
    have bound : 2 * i + bit.toNat < 2 * n := by omega
    have width : (primaryMoves n).length = 2 * n := by simp [primaryMoves_as_range]
    rw [moves, List.getElem?_append_left (by simpa only [width, movePosition] using bound),
      primaryMoves_as_range, movePosition, List.getElem?_map, List.getElem?_range bound, Option.map_some]
    have div : (2 * i + bit.toNat) / 2 = i := by omega
    have mod : ((2 * i + bit.toNat) % 2 == 1) = bit := by
      cases bit <;> simp
    rw [div, mod]
  | secondary i =>
    obtain ⟨lower, upper⟩ := secondary_of_mem_moves inside
    have width : (primaryMoves n).length = 2 * n := by simp [primaryMoves_as_range]
    have atRight : (primaryMoves n).length ≤ movePosition n (.secondary i) := by
      rw [width, movePosition]
      omega
    rw [moves, List.getElem?_append_right atRight, width, movePosition, secondaryMoves, List.getElem?_map,
      List.getElem?_range (show n + i - 2 * n < n + 2 by unfold indexCount at upper; omega),
      Option.map_some]
    have eq : n + (n + i - 2 * n) = i := by omega
    rw [eq]

def groupMass (n : Nat) (p : Nat → Rat) (i : Nat) : Rat :=
  if i < n then p (2 * i) + p (2 * i + 1) else p (n + i)

private theorem primary_mass_sum (p : Nat → Rat) (n : Nat) :
    ((List.range n).map (fun i => p (2 * i) + p (2 * i + 1))).sum =
      ((List.range (2 * n)).map p).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih,
      show 2 * (n + 1) = 2 * n + 2 by omega, List.range_add, List.map_append, List.sum_append]
    rw [show List.range 2 = [0, 1] from rfl]
    simp

theorem groupMass_sum (n : Nat) (p : Nat → Rat) :
    ((List.range (indexCount n)).map (groupMass n p)).sum = ((List.range (moveCount n)).map p).sum := by
  rw [show indexCount n = n + (n + 2) by unfold indexCount; omega, List.range_add (n := n),
    show moveCount n = 2 * n + (n + 2) by unfold moveCount; omega, List.range_add (n := 2 * n)]
  simp only [List.map_append, List.sum_append, List.map_map]
  congr 1
  · rw [← primary_mass_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simp only [groupMass, ite_eq_left (List.mem_range.mp hi)]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_def, groupMass, Nat.not_lt.mpr (Nat.le_add_right ..), ite_false]
    congr 1
    omega

open scoped BigOperators

/-- A checked mixed profile on the constructed game has unit mass over
the logical indices, including the padded primary pairs. -/
theorem groupMass_sum_of_mixed (x : RestrictedPolymatrixWSNE.GameData) (p : Nat → Nat → Rat)
    (mixed : (buildGame x).MixedProfile p) (i : Nat) (inside : i < 2) :
    (∑ j ∈ Finset.range (indexCount (sideSize x)), groupMass (sideSize x) (p i) j) = 1 := by
  have count : (buildGame x).actionCount i = moveCount (sideSize x) := by
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl
    · exact (buildGame_actionCount x).1
    · exact (buildGame_actionCount x).2
  have mass := (mixed i (show i < (buildGame x).actions.length from inside)).2
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range, groupMass_sum, ← count]
  exact mass

/-- Multiplying either recovered bit probability by the mass of its
primary pair yields its original bimatrix action probability. -/
theorem conditionalOne_factor (zero one : Rational)
    (zeroDen : 0 < zero.denominator) (oneDen : 0 < one.denominator)
    (positive : 0 < zero.toRat + one.toRat) (bit : Bool) :
    (zero.toRat + one.toRat) *
        (if bit then (conditionalOne zero one).toRat else 1 - (conditionalOne zero one).toRat) =
      (if bit then one.toRat else zero.toRat) := by
  rw [conditionalOne_toRat _ _ zeroDen oneDen positive]
  have cancellation : (zero.toRat + one.toRat) *
      (one.toRat / (zero.toRat + one.toRat)) = one.toRat := by
    rw [mul_comm (zero.toRat + one.toRat), div_mul_cancel₀ _ positive.ne']
  cases bit <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · calc
      _ = (zero.toRat + one.toRat) -
          (zero.toRat + one.toRat) * (one.toRat / (zero.toRat + one.toRat)) := by ring
      _ = zero.toRat := by rw [cancellation]; ring
  · exact cancellation

end TFNP.RePolymatrixToReBimatrix
