import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.FoldedDirections
import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.Recovery

/-! # Recovering a bisection witness without constructing its direction vector -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding
open PaddedUniqueForwardEOPL (Instance Answer)

def findsBroken (x : Instance) (leafValue : Nat) (follows : Bool) (interval : Interval) : List Bits → Bool
  | [] => false
  | guess :: more =>
    if !interval.guessesMidpoint x guess && leafValue + 1 == interval.midpoint && !follows then true
    else findsBroken x leafValue follows (boundedChild x interval guess) more

theorem findsBroken_eq {x : Instance} {interval : Interval} {guesses : List Bits}
    (fits : interval.Fits x guesses.length) :
    let leaf := (walk x interval guesses).decoded
    (if findsBroken x (x.value leaf) (x.follows leaf) interval guesses then some (.lastOrBadStep leaf) else none) =
      (walk x interval guesses).broken := by
  induction guesses generalizing interval with
  | nil => rfl
  | cons guess more ih =>
    let child := interval.child x guess
    let run := walk x child more
    have rewrite := ih (fits.child guess)
    dsimp only at rewrite
    rw [show (walk x (interval.child x guess) more).decoded = run.decoded from rfl] at rewrite
    have lower := boundedChild_eq fits guess
    simp only [findsBroken, lower, walk]
    cases midpoint : interval.guessesMidpoint x guess <;>
      cases value : x.value run.decoded + 1 == interval.midpoint <;>
      cases follows : x.follows run.decoded <;>
      simp_all only [child, run, Bool.false_eq_true, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.and_true, ↓reduceIte]

/-- Find the block whose targets disagree, reusing the two decoded vertices. -/
def recoverCollision (x : Instance) (leftLeaf rightLeaf : Bits) (axis : Option Nat) (interval : Interval) :
    List Bits → List Bits → Answer
  | p :: left, q :: right =>
    let descend := match axis with
      | none => p == q
      | some i => i < (flattenBlocks left).length
    if descend then recoverCollision x leftLeaf rightLeaf axis (boundedChild x interval p) left right
    else .duplicate (blockTarget x interval p leftLeaf) (blockTarget x interval q rightLeaf)
  | _, _ => .invalidInstance

private theorem blockTarget_eq_head (x : Instance) (interval : Interval) (guess : Bits) (more : List Bits) :
    blockTarget x interval guess (walk x interval (guess :: more)).decoded = (walk x interval (guess :: more)).targets.headD [] := by
  simp [blockTarget, walk, apply_ite Prod.fst]

private theorem walk_leaf_step (x : Instance) (interval : Interval) (guess : Bits) (more : List Bits) :
    (walk x interval (guess :: more)).decoded = (walk x (interval.child x guess) more).decoded := rfl

theorem recoverCollision_eq {x : Instance} {interval : Interval} {left right : List Bits} (axis : Option Nat)
    (fits : interval.Fits x left.length) (sameLength : left.length = right.length)
    (leftSized : ∀ p ∈ left, p.length = x.successor.inputWidth)
    (rightSized : ∀ p ∈ right, p.length = x.successor.inputWidth)
    (sameAbove : ∀ i, axis = some i → (flattenBlocks left).drop (i + 1) = (flattenBlocks right).drop (i + 1)) :
    recoverCollision x (walk x interval left).decoded (walk x interval right).decoded axis interval left right =
      match axis with
      | none => duplicateBlocks x interval left right
      | some i => opposingBlocks x interval i left right := by
  induction left generalizing interval right with
  | nil => cases axis <;> rfl
  | cons p left ih =>
    cases right with
    | nil => simp at sameLength
    | cons q right =>
      have length : left.length = right.length := Nat.succ.inj sameLength
      have leftSizes b (mem : b ∈ left) := leftSized b (List.mem_cons_of_mem _ mem)
      have rightSizes b (mem : b ∈ right) := rightSized b (List.mem_cons_of_mem _ mem)
      have widths : (flattenBlocks left).length = (flattenBlocks right).length := by
        rw [flattenBlocks_length leftSizes, flattenBlocks_length rightSizes, length]
      have switch := boundedChild_eq fits p
      cases axis with
      | none =>
        by_cases same : p = q
        · subst q
          simpa only [recoverCollision, duplicateBlocks, walk_leaf_step, beq_self_eq_true, ↓reduceIte, switch] using
            ih (fits.child p) length leftSizes rightSizes (by simp)
        · simp [recoverCollision, duplicateBlocks, same, blockTarget_eq_head]
      | some i =>
        by_cases below : i < (flattenBlocks left).length
        · have shared := sameAbove i rfl
          rw [flattenBlocks_cons, flattenBlocks_cons] at shared
          have same : p = q := by
            simpa only [Nat.sub_eq_zero_of_le below, List.drop_zero] using aboveCut_agrees widths shared
          subst q
          have subSlices : (flattenBlocks left).drop (i + 1) = (flattenBlocks right).drop (i + 1) :=
            commonBlock_preserves_slice widths shared
          simpa only [recoverCollision, opposingBlocks, walk_leaf_step, below, decide_true, ↓reduceIte, switch] using
            ih (fits.child p) length leftSizes rightSizes (fun j eq => Option.some.inj eq ▸ subSlices)
        · simp [recoverCollision, opposingBlocks, below, blockTarget_eq_head]

def recoverBoundedPair (x : Instance) (left right : Bits) (axis : Option Nat) : Answer :=
  let lp := guesses x left
  let rp := guesses x right
  let root := whole x
  let a := foldLeaf x root lp
  if findsBroken x (x.value a) (x.follows a) root lp then .lastOrBadStep a
  else
    let b := foldLeaf x root rp
    if findsBroken x (x.value b) (x.follows b) root rp then .lastOrBadStep b
    else recoverCollision x a b axis root lp rp

theorem recoverBoundedPair_eq {x : Instance} {left right : Bits} {axis : Option Nat} (valid : x.valid = true)
    (leftWidth : left.length = (inputAxes x).length) (rightWidth : right.length = (inputAxes x).length)
    (slice : ∀ i, axis = some i → left.drop (i + 1) = right.drop (i + 1)) :
    recoverBoundedPair x left right axis = recoverPair x left right axis := by
  have lFit : (whole x).Fits x (guesses x left).length := by rw [guesses_length]; exact whole_fits valid
  have rFit : (whole x).Fits x (guesses x right).length := by rw [guesses_length]; exact whole_fits valid
  have sameWidth := (guesses_length x left).trans (guesses_length x right).symm
  have align : ∀ i, axis = some i → (flattenBlocks (guesses x left)).drop (i + 1) =
      (flattenBlocks (guesses x right)).drop (i + 1) := by
    intro i eq
    rw [show flattenBlocks (guesses x left) = left from guesses_reconstruct leftWidth,
      show flattenBlocks (guesses x right) = right from guesses_reconstruct rightWidth]
    exact slice i eq
  obtain lBroken := findsBroken_eq lFit
  obtain rBroken := findsBroken_eq rFit
  dsimp only at lBroken rBroken
  simp only [recoverBoundedPair, recoverPair, foldLeaf_eq, leafVertex_eq lFit, leafVertex_eq rFit, ← lBroken, ← rBroken]
  let a := (walk x (whole x) (guesses x left)).decoded
  let b := (walk x (whole x) (guesses x right)).decoded
  by_cases first : findsBroken x (x.value a) (x.follows a) (whole x) (guesses x left) = true
  · rw [ite_eq_left first, ite_eq_left first]
  · rw [ite_eq_right first, ite_eq_right first]
    by_cases second : findsBroken x (x.value b) (x.follows b) (whole x) (guesses x right) = true
    · rw [ite_eq_left second, ite_eq_left second]
    · rw [ite_eq_right second, ite_eq_right second]
      cases axis <;> simpa only using
        recoverCollision_eq _ lFit sameWidth (guesses_width leftWidth) (guesses_width rightWidth) align

def recoverBounded (input : Instance × OPDC.Answer) : Answer :=
  let (x, result) := input
  if x.valid then
    match result with
    | .fixedPoint p => .lastOrBadStep (foldLeaf x (whole x) (guesses x p))
    | .duplicate _ p q => recoverBoundedPair x p q none
    | .opposing slice p q => recoverBoundedPair x p q (some (slice.length - 1))
    | .invalidInstance | .outward .. => .invalidInstance
  else .invalidInstance

theorem recoverBounded_fixedPoint_eq {x : Instance} (valid : x.valid = true) (p : Bits) :
    recoverBounded (x, .fixedPoint p) = recover (x, .fixedPoint p) := by
  have fit : (whole x).Fits x (guesses x p).length := by rw [guesses_length]; exact whole_fits valid
  have broken := findsBroken_eq fit
  dsimp only at broken
  simp only [recoverBounded, recover, valid, ↓reduceIte, foldLeaf_eq, leafVertex_eq fit, ← broken]
  split <;> rfl

end TFNP.PaddedLineBisection
