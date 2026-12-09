import TFNP.Reductions.EndOfLineToStrongSperner.FoldAxisGeometry

/-! # A fold schedule composes compatible grid widths -/

namespace TFNP.PlanarPath

/-- Each entry restores the old first coordinate and discards one new
coordinate. Entries run from the outermost fold toward the original grid. -/
def FoldChain (first last : Nat) : List FoldStep → Prop
  | [] => first = last
  | step :: rest => first = step.chunk+2 ∧ 3 ≤ step.chunk ∧ step.originalLast ≤ 3*step.chunk ∧
      FoldChain step.originalLast last rest

private theorem foldTick_chain (last : Nat) (state : Nat × List FoldStep)
    (chain : FoldChain state.1 last state.2) :
    FoldChain (foldTick state).1 last (foldTick state).2 := by
  rcases state with ⟨n,steps⟩
  by_cases small : n ≤ 7
  · simpa only [foldTick,small,↓reduceIte] using chain
  · have bounds := foldTick_bounds n (Nat.lt_of_not_ge small)
    simp only [foldTick,small,↓reduceIte,FoldChain]
    exact ⟨True.intro,bounds.1,bounds.2.1,chain⟩

theorem axisFoldSchedule_chain (n : Nat) : FoldChain (axisFoldSchedule n).1 n (axisFoldSchedule n).2 := by
  have foldPreserves (fuel : List Unit) (state : Nat × List FoldStep) (chain : FoldChain state.1 n state.2) :
      FoldChain (fuel.foldl (fun acc _ => foldTick acc) state).1 n
        (fuel.foldl (fun acc _ => foldTick acc) state).2 := by
    induction fuel generalizing state with
    | nil => exact chain
    | cons _ rest ih => exact ih _ (foldTick_chain n state chain)
  exact foldPreserves _ (n,[]) rfl

/-- The common final grid side is eight. A face at a smaller last index is
extended by repeating its boundary values. -/
def padAxis (limit : Nat) (p : Nat × List Nat) : Nat × List Nat := (min limit p.1,p.2)

private def unpackFold (p : Nat × List Nat) : GridPoint × List Nat :=
  (⟨p.1,p.2.headD 0⟩,p.2.tail)

def unfoldFold (step : FoldStep) (p : Nat × List Nat) : Nat × List Nat :=
  clippedFoldSample step (unpackFold p)

def restoreAxis (steps : List FoldStep) (point : Nat × List Nat) : Nat × List Nat :=
  steps.foldl (fun p step => unfoldFold step p) point

theorem unfoldFold_length (step : FoldStep) (p : Nat × List Nat) :
    (unfoldFold step p).2.length = p.2.length-1 := by
  simp [unfoldFold,unpackFold,clippedFoldSample,List.length_tail]

theorem restoreAxis_length (steps : List FoldStep) (point : Nat × List Nat) :
    (restoreAxis steps point).2.length = point.2.length-steps.length := by
  induction steps generalizing point with
  | nil => simp [restoreAxis]
  | cons step tail ih =>
    rw [show restoreAxis (step::tail) point = restoreAxis tail (unfoldFold step point) from rfl,ih,
      unfoldFold_length,List.length_cons]
    omega

theorem restoreAxis_bounded (first last : Nat) (steps : List FoldStep) (chain : FoldChain first last steps)
    (point : Nat × List Nat) (bounds : point.1 ≤ first) : (restoreAxis steps point).1 ≤ last := by
  induction steps generalizing first point with
  | nil =>
    change first = last at chain
    exact chain ▸ bounds
  | cons step tail ih =>
    exact ih step.originalLast chain.2.2.2 (unfoldFold step point) (min_le_left ..)

ptime_compile restoreAxis

end TFNP.PlanarPath
