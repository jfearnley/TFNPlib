import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.BlockGeometry

/-! # Opposing directions give two distinct midpoint vertices -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding
open PaddedUniqueForwardEOPL (Instance Answer)

def opposingBlocks (x : Instance) (interval : Interval) (axis : Nat) : List Bits → List Bits → Answer
  | p :: left, q :: right =>
    if axis < (flattenBlocks left).length then opposingBlocks x (interval.child x p) axis left right
    else .duplicate ((walk x interval (p :: left)).targets.headD []) ((walk x interval (q :: right)).targets.headD [])
  | _, _ => .invalidInstance

theorem opposingBlocks_correct {x : Instance} {interval : Interval} {left right : List Bits} {axis : Nat}
    (valid : x.valid = true) (fits : interval.Fits x left.length) (count : left.length = right.length)
    (leftSized : ∀ b ∈ left, b.length = x.successor.inputWidth)
    (rightSized : ∀ b ∈ right, b.length = x.successor.inputWidth)
    (leftQuiet : (walk x interval left).broken = none) (rightQuiet : (walk x interval right).broken = none)
    (sameSlice : (flattenBlocks left).drop (axis + 1) = (flattenBlocks right).drop (axis + 1))
    (leftFixed : (flattenBlocks left).take axis = (flattenBlocks (walk x interval left).targets).take axis)
    (rightFixed : (flattenBlocks right).take axis = (flattenBlocks (walk x interval right).targets).take axis)
    (different : (flattenBlocks (walk x interval left).targets)[axis]?.getD false ≠
      (flattenBlocks (walk x interval right).targets)[axis]?.getD false) :
    PaddedUniqueForwardEOPL.IsSolution x (opposingBlocks x interval axis left right) := by
  induction left generalizing right interval with
  | nil =>
    have empty : right = [] := List.length_eq_zero_iff.mp count.symm
    subst right
    exact (different rfl).elim
  | cons p left ih =>
    cases right with
    | nil => simp at count
    | cons q right =>
      let leftChild := walk x (interval.child x p) left
      let rightChild := walk x (interval.child x q) right
      have restCount : left.length = right.length := Nat.succ.inj count
      have leftWidths (b) (inside : b ∈ left) := leftSized b (List.mem_cons_of_mem _ inside)
      have rightWidths (b) (inside : b ∈ right) := rightSized b (List.mem_cons_of_mem _ inside)
      have widthLeft := flattenBlocks_length leftWidths
      have widthRight := flattenBlocks_length rightWidths
      have sameWidth := widthLeft.trans ((congrArg (· * x.successor.inputWidth) restCount).trans widthRight.symm)
      have leftTarget := walk_targets valid (interval.child x p) left leftWidths
      have rightTarget := walk_targets valid (interval.child x q) right rightWidths
      have leftWidth : (flattenBlocks left).length = (flattenBlocks leftChild.targets).length := by
        rw [widthLeft, flattenBlocks_length leftTarget.2, leftTarget.1]
      have rightWidth : (flattenBlocks right).length = (flattenBlocks rightChild.targets).length := by
        rw [widthRight, flattenBlocks_length rightTarget.2, rightTarget.1]
      rw [flattenBlocks_cons, walk_targets_cons x interval p left, flattenBlocks_cons] at leftFixed
      rw [flattenBlocks_cons, walk_targets_cons x interval q right, flattenBlocks_cons] at rightFixed
      rw [walk_targets_cons x interval p left, flattenBlocks_cons, walk_targets_cons x interval q right,
        flattenBlocks_cons] at different
      simp only [flattenBlocks_cons] at sameSlice
      have leftLower := lowerBlocks_fixed leftWidth leftFixed
      have rightLower := lowerBlocks_fixed rightWidth rightFixed
      by_cases below : axis < (flattenBlocks left).length
      · have same : p = q := by
          have equalHead := aboveCut_agrees sameWidth sameSlice
          simpa only [Nat.sub_eq_zero_of_le below, List.drop_zero] using equalHead
        subst q
        have cutHere : axis < (flattenBlocks leftChild.targets).length := leftWidth ▸ below
        have cutThere : axis < (flattenBlocks (walk x (interval.child x p) right).targets).length :=
          rightWidth ▸ (sameWidth ▸ below)
        rw [List.getElem?_append_left cutHere, List.getElem?_append_left cutThere] at different
        simpa only [opposingBlocks, below, ↓reduceIte] using
          ih (fits.child p) restCount leftWidths rightWidths (quiet_child leftQuiet) (quiet_child rightQuiet)
            (commonBlock_preserves_slice sameWidth sameSlice) leftLower rightLower different
      · have atBlock : (flattenBlocks left).length ≤ axis := Nat.le_of_not_gt below
        have leftAll : leftChild.targets = left := by
          have pieces : flattenBlocks left = flattenBlocks leftChild.targets := by
            rwa [List.take_of_length_le atBlock, List.take_of_length_le (leftWidth ▸ atBlock)] at leftLower
          exact (blocks_flatten_injective leftWidths leftTarget.2 leftTarget.1.symm pieces).symm
        have rightAll : rightChild.targets = right := by
          have within : (flattenBlocks right).length ≤ axis := sameWidth ▸ atBlock
          have pieces : flattenBlocks right = flattenBlocks rightChild.targets := by
            rwa [List.take_of_length_le within, List.take_of_length_le (rightWidth ▸ within)] at rightLower
          exact (blocks_flatten_injective rightWidths rightTarget.2 rightTarget.1.symm pieces).symm
        have differentTargets : (walk x interval (p :: left)).targets.headD [] ≠
            (walk x interval (q :: right)).targets.headD [] := by
          rw [List.getElem?_append_right (leftWidth ▸ atBlock),
            List.getElem?_append_right (rightWidth ▸ (sameWidth ▸ atBlock))] at different
          rw [← rightWidth, ← sameWidth, leftWidth] at different
          intro equal
          exact different (by rw [equal])
        have rightFits : interval.Fits x (right.length + 1) := by rw [← restCount]; exact fits
        simpa only [opposingBlocks, below, ↓reduceIte] using
          walk_midpoint_collision valid fits rightFits leftQuiet rightQuiet leftAll rightAll differentTargets

end TFNP.PaddedLineBisection
