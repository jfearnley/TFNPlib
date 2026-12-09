import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.WidthContracts

/-! # Iterative bisection with one accumulator per pass -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding PTime.SourceMeasurement
open PaddedUniqueForwardEOPL (Instance)

def foldLeaf (x : Instance) (interval : Interval) (blocks : List Bits) : Bits :=
  (blocks.foldl (boundedChild x) interval).first.take x.successor.inputWidth

theorem foldLeaf_eq (x : Instance) (interval : Interval) (blocks : List Bits) :
    foldLeaf x interval blocks = leafVertex x interval blocks := by
  induction blocks generalizing interval with
  | nil => rfl
  | cons guess more ih => exact ih (boundedChild x interval guess)

def addTarget (x : Instance) (leaf : Bits) (state : Interval × List Bits) (guess : Bits) : Interval × List Bits :=
  (boundedChild x state.1 guess, fitBlock guess (blockTarget x state.1 guess leaf) :: state.2)

theorem addTarget_widths (x : Instance) (leaf : Bits) (state : Interval × List Bits) (guess : Bits) :
    (addTarget x leaf state guess).1.first.length ≤ x.successor.inputs.length ∧
      natBits (addTarget x leaf state guess).1.low ≤ x.potential.outputs.length ∧
      natBits (addTarget x leaf state guess).1.span ≤ x.potential.outputs.length ∧
      (addTarget x leaf state guess).2.length = state.2.length + 1 ∧
      maximumOf List.length (addTarget x leaf state guess).2 ≤ max (maximumOf List.length state.2) guess.length := by
  obtain ⟨first, low, span⟩ := childWidths x state.1 guess
  refine ⟨first, low, span, rfl, ?_⟩
  simp only [addTarget, maximumOf, List.foldr_cons, fitBlock_length]
  exact le_of_eq (max_comm ..)

ptime_source_postcondition addTarget using addTarget_widths

def foldTargets (x : Instance) (leaf : Bits) (interval : Interval) (blocks : List Bits) : List Bits :=
  (blocks.foldl (addTarget x leaf) (interval, [])).2

theorem foldTargets_eq (x : Instance) (leaf : Bits) (interval : Interval) (blocks : List Bits) :
    foldTargets x leaf interval blocks = (scanTargets x leaf interval blocks).reverse := by
  have fold (interval : Interval) (blocks : List Bits) (built : List Bits) :
      (blocks.foldl (addTarget x leaf) (interval, built)).2 = (scanTargets x leaf interval blocks).reverse ++ built := by
    induction blocks generalizing interval built with
    | nil => rfl
    | cons guess more ih =>
      simp only [List.foldl_cons, scanTargets, List.reverse_cons, List.append_assoc]
      exact ih _ _
  simpa only [foldTargets, List.append_nil] using fold interval blocks []

structure LeafData where
  nextValue : Nat
  follows : Bool
  successor : Bits
  deriving BinaryEncoding

def prepareLeafData (input : Instance × Bits) : LeafData :=
  let (x, leaf) := input
  let successor := x.successor.eval leaf
  let nextValue := x.value leaf + 1
  ⟨nextValue, x.active successor && x.value successor == nextValue, successor⟩

def addCachedTarget (x : Instance) (data : LeafData) (state : Interval × List Bits) (guess : Bits) : Interval × List Bits :=
  let secondHalf := state.1.guessesMidpoint x guess
  let half := state.1.half
  let midpoint := state.1.midpoint
  let child : Interval := if secondHalf then ⟨guess, midpoint, half⟩ else ⟨state.1.first, state.1.low, half⟩
  let capacity := x.lastValue + 1
  let bounded : Interval := ⟨child.first.take x.successor.inputWidth, child.low % capacity, child.span % capacity⟩
  let target := if secondHalf then guess
    else if data.nextValue == midpoint then if data.follows then data.successor else guess
    else x.successor.zero
  (bounded, fitBlock guess target :: state.2)

theorem addCachedTarget_eq (x : Instance) (leaf : Bits) (state : Interval × List Bits) (guess : Bits) :
    addCachedTarget x (prepareLeafData (x, leaf)) state guess = addTarget x leaf state guess := rfl

theorem addCachedTarget_widths (x : Instance) (data : LeafData) (state : Interval × List Bits) (guess : Bits) :
    (addCachedTarget x data state guess).1.first.length ≤ x.successor.inputs.length ∧
      natBits (addCachedTarget x data state guess).1.low ≤ x.potential.outputs.length ∧
      natBits (addCachedTarget x data state guess).1.span ≤ x.potential.outputs.length ∧
      (addCachedTarget x data state guess).2.length = state.2.length + 1 ∧
      maximumOf List.length (addCachedTarget x data state guess).2 ≤ max (maximumOf List.length state.2) guess.length := by
  obtain ⟨first, low, span, count, size⟩ := addTarget_widths x [] state guess
  refine ⟨first, low, span, count, ?_⟩
  simp only [addCachedTarget, maximumOf, List.foldr_cons, fitBlock_length]
  exact le_of_eq (max_comm ..)

ptime_source_postcondition addCachedTarget using addCachedTarget_widths

def foldCachedTargets (x : Instance) (data : LeafData) (interval : Interval) (blocks : List Bits) : List Bits :=
  (blocks.foldl (addCachedTarget x data) (interval, [])).2

theorem foldCachedTargets_eq (x : Instance) (leaf : Bits) (interval : Interval) (blocks : List Bits) :
    foldCachedTargets x (prepareLeafData (x, leaf)) interval blocks = foldTargets x leaf interval blocks := by
  simp only [foldCachedTargets, foldTargets, show addCachedTarget x (prepareLeafData (x, leaf)) = addTarget x leaf from
    funext fun state => funext fun guess => addCachedTarget_eq x leaf state guess]

def foldDirectionBits (input : Instance × Bits) : Bits :=
  let (x, bits) := input
  if x.valid then
    let guessed := guesses x bits
    let root := whole x
    let leaf := foldLeaf x root guessed
    let target := (foldTargets x leaf root guessed).flatten
    (bits.zip target).flatMap fun (a, b) => toward a b
  else bits.flatMap fun _ => [false, false]

theorem foldDirectionBits_eq : foldDirectionBits = boundedDirectionBits := by
  funext input
  obtain ⟨x, p⟩ := input
  simp only [foldDirectionBits, boundedDirectionBits, foldLeaf_eq, foldTargets_eq]

end TFNP.PaddedLineBisection
