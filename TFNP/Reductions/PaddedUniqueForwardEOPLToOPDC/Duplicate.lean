import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.BlockGeometry

/-! # Two slice fixed points give two active vertices of one potential -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding
open PaddedUniqueForwardEOPL (Instance Answer)

def duplicateBlocks (x : Instance) (interval : Interval) : List Bits → List Bits → Answer
  | p :: left, q :: right =>
    if p == q then duplicateBlocks x (interval.child x p) left right
    else .duplicate ((walk x interval (p :: left)).targets.headD []) ((walk x interval (q :: right)).targets.headD [])
  | _, _ => .invalidInstance

theorem duplicateBlocks_correct {x : Instance} {interval : Interval} {left right : List Bits} {cut : Nat}
    (valid : x.valid = true) (fits : interval.Fits x left.length) (count : left.length = right.length)
    (leftSized : ∀ b ∈ left, b.length = x.successor.inputWidth)
    (rightSized : ∀ b ∈ right, b.length = x.successor.inputWidth)
    (leftQuiet : (walk x interval left).broken = none) (rightQuiet : (walk x interval right).broken = none)
    (different : flattenBlocks left ≠ flattenBlocks right)
    (sameSlice : (flattenBlocks left).drop cut = (flattenBlocks right).drop cut)
    (leftFixed : (flattenBlocks left).take cut = (flattenBlocks (walk x interval left).targets).take cut)
    (rightFixed : (flattenBlocks right).take cut = (flattenBlocks (walk x interval right).targets).take cut) :
    PaddedUniqueForwardEOPL.IsSolution x (duplicateBlocks x interval left right) := by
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
      simp only [flattenBlocks_cons] at sameSlice different
      have leftLower := lowerBlocks_fixed leftWidth leftFixed
      have rightLower := lowerBlocks_fixed rightWidth rightFixed
      by_cases same : p = q
      · subst q
        have distinct : flattenBlocks left ≠ flattenBlocks right := fun eq => different (by rw [eq])
        simpa only [duplicateBlocks, beq_self_eq_true, ↓reduceIte] using
          ih (fits.child p) restCount leftWidths rightWidths (quiet_child leftQuiet) (quiet_child rightQuiet)
            distinct (commonBlock_preserves_slice sameWidth sameSlice) leftLower rightLower
      · have inside : (flattenBlocks left).length < cut := differingBlock_hits_slice sameWidth same sameSlice
        have leftAll : leftChild.targets = left := by
          have pieces : flattenBlocks left = flattenBlocks leftChild.targets := by
            rwa [List.take_of_length_le inside.le, List.take_of_length_le (leftWidth ▸ inside.le)] at leftLower
          exact blocks_flatten_injective leftWidths leftTarget.2 leftTarget.1.symm pieces |>.symm
        have rightAll : rightChild.targets = right := by
          have within : (flattenBlocks right).length ≤ cut := sameWidth ▸ inside.le
          have pieces : flattenBlocks right = flattenBlocks rightChild.targets := by
            rwa [List.take_of_length_le within, List.take_of_length_le (rightWidth ▸ within)] at rightLower
          exact blocks_flatten_injective rightWidths rightTarget.2 rightTarget.1.symm pieces |>.symm
        have differentTargets : (walk x interval (p :: left)).targets.headD [] ≠
            (walk x interval (q :: right)).targets.headD [] := by
          intro eq
          have leftPart := upperBlock_fixed leftWidth leftFixed
          have rightPart := upperBlock_fixed rightWidth rightFixed
          rw [← sameWidth, ← eq] at rightPart
          have above := aboveCut_agrees sameWidth sameSlice
          have below := leftPart.trans rightPart.symm
          exact same (by rw [← List.take_append_drop (cut - (flattenBlocks left).length) p, below, above,
            List.take_append_drop])
        have rightFits : interval.Fits x (right.length + 1) := by rw [← restCount]; exact fits
        simpa only [duplicateBlocks, beq_iff_eq, same, ↓reduceIte] using
          walk_midpoint_collision valid fits rightFits leftQuiet rightQuiet leftAll rightAll differentTargets

end TFNP.PaddedLineBisection
