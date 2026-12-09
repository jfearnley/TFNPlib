import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.Correctness

/-! # Recover an OPDC answer with the same two certified bisection passes -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding
open PaddedUniqueForwardEOPL (Instance Answer IsSolution)

structure InspectedPath where
  leaf : Bits
  follows : Bool
  targets : List Bits
  deriving BinaryEncoding

def inspectPath (x : Instance) (root : Interval) (blocks : List Bits) : InspectedPath :=
  let leaf := foldLeaf x root blocks
  let data := prepareLeafData (x, leaf)
  ⟨leaf, data.follows, (foldCachedTargets x data root blocks).reverse⟩

def chooseTargets (axis : Option Nat) : List Bits → List Bits → List Bits → List Bits → Answer
  | p :: left, q :: right, a :: targets, b :: others =>
    let descend := match axis with
      | none => p == q
      | some i => i < (flattenBlocks left).length
    if descend then chooseTargets axis left right targets others else .duplicate a b
  | _, _, _, _ => .invalidInstance

private theorem chooseTargets_eq {x : Instance} {interval : Interval} {left right : List Bits} (axis : Option Nat)
    (sameLength : left.length = right.length) (leftSized : ∀ p ∈ left, p.length = x.successor.inputWidth)
    (rightSized : ∀ p ∈ right, p.length = x.successor.inputWidth)
    (sameAbove : ∀ i, axis = some i → (flattenBlocks left).drop (i + 1) = (flattenBlocks right).drop (i + 1)) :
    chooseTargets axis left right (walk x interval left).targets (walk x interval right).targets =
      match axis with | none => duplicateBlocks x interval left right | some i => opposingBlocks x interval i left right := by
  induction left generalizing right interval with
  | nil => cases axis <;> rfl
  | cons p left ih =>
    cases right with
    | nil => simp at sameLength
    | cons q right =>
      have length := Nat.succ.inj sameLength
      have leftSize := fun b mem => leftSized b (List.mem_cons_of_mem _ mem)
      have rightSize := fun b mem => rightSized b (List.mem_cons_of_mem _ mem)
      have flat : (flattenBlocks left).length = (flattenBlocks right).length := by
        rw [flattenBlocks_length leftSize, flattenBlocks_length rightSize, length]
      rw [walk_targets_cons x interval p left, walk_targets_cons x interval q right]
      cases axis with
      | none =>
        by_cases eq : p = q
        · subst q
          simp only [chooseTargets, duplicateBlocks, beq_self_eq_true, ↓reduceIte]
          exact ih length leftSize rightSize (by simp)
        · simp [chooseTargets, duplicateBlocks, eq]
      | some i =>
        by_cases below : i < (flattenBlocks left).length
        · have shared := sameAbove i rfl
          rw [flattenBlocks_cons, flattenBlocks_cons] at shared
          have same : p = q := by
            simpa only [Nat.sub_eq_zero_of_le below, List.drop_zero] using aboveCut_agrees flat shared
          subst q
          have tail : (flattenBlocks left).drop (i + 1) = (flattenBlocks right).drop (i + 1) :=
            commonBlock_preserves_slice flat shared
          simp only [chooseTargets, opposingBlocks, below, decide_true, ↓reduceIte]
          exact ih length leftSize rightSize (fun j eq => Option.some.inj eq ▸ tail)
        · simp [chooseTargets, opposingBlocks, below]

private theorem inspectPath_eq {x : Instance} {root : Interval} {blocks : List Bits} (valid : x.valid = true)
    (fits : root.Fits x blocks.length) (sized : ∀ p ∈ blocks, p.length = x.successor.inputWidth) :
    let path := walk x root blocks
    inspectPath x root blocks = ⟨path.decoded, x.follows path.decoded, path.targets⟩ := by
  simp only [inspectPath, foldCachedTargets_eq, foldLeaf_eq, leafVertex_eq fits, foldTargets_eq, List.reverse_reverse,
    scanTargets_eq valid fits sized]
  rfl

def finishInspection (axis : Option Nat) (left right : List Bits) (a b : InspectedPath) : Answer :=
  if !a.follows then .lastOrBadStep a.leaf else if !b.follows then .lastOrBadStep b.leaf
  else chooseTargets axis left right a.targets b.targets

def recoverProjectedPair (x : Instance) (left right : Bits) (axis : Option Nat) : Answer :=
  let lp := guesses x left
  let rp := guesses x right
  finishInspection axis lp rp (inspectPath x (whole x) lp) (inspectPath x (whole x) rp)

private theorem follows_quiet {x : Instance} {root : Interval} {blocks : List Bits}
    (fits : root.Fits x blocks.length) (follows : x.follows (walk x root blocks).decoded = true) :
    (walk x root blocks).broken = none := by
  have noBroken (value : Nat) (v : Interval) (ps : List Bits) : findsBroken x value true v ps = false := by
    induction ps generalizing v with
    | nil => rfl
    | cons p ps ih => simp [findsBroken, ih]
  have same := findsBroken_eq fits
  dsimp only at same
  simpa only [follows, noBroken, Bool.false_eq_true, ↓reduceIte] using same.symm

private theorem recoverProjectedPair_solution {x : Instance} {left right : Bits} {axis : Option Nat}
    (valid : x.valid = true) (leftWidth : left.length = (inputAxes x).length) (rightWidth : right.length = (inputAxes x).length)
    (sameAbove : ∀ i, axis = some i → left.drop (i + 1) = right.drop (i + 1))
    (old : IsSolution x (recoverPair x left right axis)) : IsSolution x (recoverProjectedPair x left right axis) := by
  let lp := guesses x left
  let rp := guesses x right
  let root := whole x
  have leftFits : root.Fits x lp.length := by rw [guesses_length]; exact whole_fits valid
  have rightFits : root.Fits x rp.length := by rw [guesses_length]; exact whole_fits valid
  have len : lp.length = rp.length := (guesses_length ..).trans (guesses_length ..).symm
  have lsz := guesses_width leftWidth
  have rsz := guesses_width rightWidth
  have lmap : flattenBlocks lp = left := guesses_reconstruct leftWidth
  have rmap : flattenBlocks rp = right := guesses_reconstruct rightWidth
  have align (i : Nat) (eq : axis = some i) : (flattenBlocks lp).drop (i + 1) = (flattenBlocks rp).drop (i + 1) := by
    rw [lmap, rmap]
    exact sameAbove i eq
  change IsSolution x (finishInspection axis lp rp (inspectPath x root lp) (inspectPath x root rp))
  rw [inspectPath_eq valid leftFits lsz, inspectPath_eq valid rightFits rsz]
  dsimp only [finishInspection]
  by_cases a : x.follows (walk x root lp).decoded = true
  · by_cases b : x.follows (walk x root rp).decoded = true
    · have lQuiet := follows_quiet leftFits a
      have rQuiet := follows_quiet rightFits b
      simp only [a, b, Bool.not_true, Bool.false_eq_true, ↓reduceIte, chooseTargets_eq axis len lsz rsz align]
      dsimp only [root, lp, rp] at lQuiet rQuiet
      cases axis <;> simpa only [recoverPair, lQuiet, rQuiet] using old
    · have point := walk_decoded rightFits
      simp [a, b, IsSolution, PaddedUniqueForwardEOPL.check, valid, point.1, point.2.1]
  · have point := walk_decoded leftFits
    simp [a, IsSolution, PaddedUniqueForwardEOPL.check, valid, point.1, point.2.1]

def recoverProjected (input : Instance × OPDC.Answer) : Answer :=
  let (x, result) := input
  if x.valid then
    match result with
    | .fixedPoint p => .lastOrBadStep (inspectPath x (whole x) (guesses x p)).leaf
    | .duplicate _ p q => recoverProjectedPair x p q none
    | .opposing slice p q => recoverProjectedPair x p q (some (slice.length - 1))
    | .invalidInstance | .outward .. => .invalidInstance
  else .invalidInstance

theorem recoverProjected_correct (x : Instance) (c : BooleanCircuit)
    (cubeValid : (attachCube (x, c)).valid = true) (inputWidth : c.inputWidth = (inputAxes x).length)
    (evaluate : ∀ p, p.length = (inputAxes x).length → c.eval p = directionBits (x, p))
    (answer : OPDC.Answer) (solution : OPDC.IsSolution (attachCube (x, c)) answer) :
    IsSolution x (recoverProjected (x, answer)) := by
  have old := recover_correct x c cubeValid inputWidth evaluate answer solution
  by_cases valid : x.valid = true
  · let cube := attachCube (x, c)
    have width {p : Bits} (good : OPDC.pointCheck cube p = true) : p.length = (inputAxes x).length :=
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp good).1).trans inputWidth
    cases answer with
    | fixedPoint p =>
      have oldBounded := recoverBounded_correct x c cubeValid inputWidth evaluate (.fixedPoint p) solution
      simpa only [recoverProjected, recoverBounded, inspectPath, valid, ↓reduceIte] using oldBounded
    | invalidInstance | outward => simpa only [recoverProjected, recover, valid, ↓reduceIte] using old
    | duplicate _ p q =>
      simp only [OPDC.IsSolution, OPDC.check, cubeValid, Bool.true_and, Bool.and_eq_true] at solution
      obtain ⟨⟨⟨⟨⟨⟨_, pGood⟩, qGood⟩, _⟩, _⟩, _⟩, _⟩ := solution
      simpa only [recoverProjected, valid, ↓reduceIte] using
        recoverProjectedPair_solution (axis := none) valid (width pGood) (width qGood) (by simp)
          (by simpa only [recover, valid, ↓reduceIte] using old)
    | opposing slice p q =>
      simp only [OPDC.IsSolution, OPDC.check, cubeValid, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at solution
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨sliceOK, pGood⟩, qGood⟩, shared⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := solution
      have positive : 0 < slice.length := of_decide_eq_true (Bool.and_eq_true_iff.mp sliceOK).1
      have suffix := cubeSameSuffix (width pGood) (width qGood) shared
      have align (i : Nat) (eq : some (slice.length - 1) = some i) : p.drop (i + 1) = q.drop (i + 1) := by
        rw [← Option.some.inj eq, Nat.sub_add_cancel positive]
        exact suffix
      simpa only [recoverProjected, valid, ↓reduceIte] using
        recoverProjectedPair_solution valid (width pGood) (width qGood) align
          (by simpa only [recover, valid, ↓reduceIte] using old)
  · simpa only [recoverProjected, recover, ite_eq_right valid] using old

end TFNP.PaddedLineBisection
