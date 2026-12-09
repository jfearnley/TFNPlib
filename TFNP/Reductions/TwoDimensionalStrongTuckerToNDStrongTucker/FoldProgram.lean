import TFNP.Data.GridCoordinates
import TFNP.Problems.NDStrongTucker
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldedAxis

/-! # A succinct circuit program for the folded Strong Tucker grid -/

namespace TFNP.StrongTuckerFolding

open PlanarPath
open LocalOpt (unsigned)
open PTime.Encoding

structure Decoration where
  cap : Bool
  direction : Bool
  deriving Repr, DecidableEq, BinaryEncoding

def decorate (decoration : Decoration) (label : Bits) : Bits :=
  decoration.direction :: if decoration.cap then label.map (fun _ => decoration.direction) else label

private def unpackTracePoint (point : AxisPoint Unit) : GridPoint × (List Nat × Unit) :=
  match point.2.1 with
  | [] => (⟨point.1, 0⟩, [], point.2.2)
  | next :: rest => (⟨point.1, next⟩, rest, point.2.2)

private theorem unpackTracePoint_eq (point : AxisPoint Unit) : unpackTracePoint point = unpackAxis point := by
  rcases point with ⟨x, coords, payload⟩
  cases coords <;> rfl

def traceAxis : List FoldStep → AxisPoint Unit → Nat × List Decoration
  | [], point => (point.1, [])
  | step :: more, point =>
    let unpacked := unpackTracePoint point
    let next := traceAxis more (symmetricFoldSample step unpacked)
    (next.1, ⟨snakeCap step.chunk unpacked.1, snakeDirection step.chunk unpacked.1⟩ :: next.2)

structure SquarePlan where
  sourceLast : Nat
  foldedLast : Nat
  steps : List FoldStep
  deriving Repr, DecidableEq, BinaryEncoding

def squarePlan (x : Tucker.Instance) : SquarePlan :=
  let last := x.bounds.headD 0
  let plan := symmetricAxisSchedule last
  ⟨last, plan.1, plan.2⟩

def applyAxisPlan (plan : SquarePlan) (coordinate : Nat) (added : List Nat) : Nat × List Decoration :=
  let p := symmetricPad plan.foldedLast (finalAxisMargin plan.foldedLast) coordinate
  let traced := traceAxis plan.steps (p, added, ())
  (evenWidthDecode plan.sourceLast traced.1, traced.2)

abbrev AxisTraceInput := SquarePlan × Nat × List Nat
abbrev AxisTrace := Nat × List Decoration
abbrev AxisTraceState := Nat × List Nat × List Decoration

def recordAxisTrace (state : AxisTraceState) (step : FoldStep) : AxisTraceState :=
  let p := unpackTracePoint (state.1, state.2.1, ())
  let next := symmetricFoldSample step p
  (next.1, next.2.1, ⟨snakeCap step.chunk p.1, snakeDirection step.chunk p.1⟩ :: state.2.2)

theorem recordAxisTrace_bounds (state : AxisTraceState) (step : FoldStep) :
    (recordAxisTrace state step).1 ≤ step.originalLast ∧
      (recordAxisTrace state step).2.1.length ≤ state.2.1.length ∧
      (recordAxisTrace state step).2.2.length = state.2.2.length + 1 := by
  refine ⟨min_le_left .., ?_, rfl⟩
  rcases state with ⟨coordinate, added, trace⟩
  cases added <;> simp [recordAxisTrace, symmetricFoldSample, paddedSample, foldSample, unpackTracePoint]

ptime_source_postcondition recordAxisTrace using recordAxisTrace_bounds

def runAxisTrace (input : AxisTraceInput) : AxisTrace :=
  let (plan, coordinate, added) := input
  let start := symmetricPad plan.foldedLast (finalAxisMargin plan.foldedLast) coordinate
  let scanned := plan.steps.foldl recordAxisTrace (start, added, [])
  (evenWidthDecode plan.sourceLast scanned.1, scanned.2.2.reverse)

private theorem recordAxisTrace_eq (steps : List FoldStep) (coordinate : Nat) (added : List Nat)
    (before : List Decoration) :
    let scan := steps.foldl recordAxisTrace (coordinate, added, before)
    let trace := traceAxis steps (coordinate, added, ())
    scan.1 = trace.1 ∧ scan.2.2.reverse = before.reverse ++ trace.2 := by
  induction steps generalizing coordinate added before with
  | nil => simp [traceAxis]
  | cons step steps ih =>
    let point := unpackTracePoint (coordinate, added, ())
    let next := symmetricFoldSample step point
    let decoration : Decoration := ⟨snakeCap step.chunk point.1, snakeDirection step.chunk point.1⟩
    have eq := ih next.1 next.2.1 (decoration :: before)
    have unit : (next.1, next.2.1, ()) = next := by rcases next with ⟨_, _, ⟨⟩⟩; rfl
    simpa only [List.foldl_cons, recordAxisTrace, traceAxis, ← show next = _ from rfl,
      ← show decoration = _ from rfl, unit, List.reverse_cons, List.append_assoc, List.singleton_append] using eq

theorem runAxisTrace_eq (input : AxisTraceInput) :
    runAxisTrace input = applyAxisPlan input.1 input.2.1 input.2.2 := by
  rcases input with ⟨plan, coordinate, added⟩
  have eq := recordAxisTrace_eq plan.steps (symmetricPad plan.foldedLast (finalAxisMargin plan.foldedLast) coordinate) added []
  simp only [runAxisTrace, applyAxisPlan, List.reverse_nil, List.nil_append, eq.1, eq.2]

def restoreCoordinateStep (state : Nat × List Nat) (step : FoldStep) : Nat × List Nat :=
  let point := unpackTracePoint (state.1, state.2, ())
  let next := symmetricFoldSample step point
  (next.1, next.2.1)

def restoreTraceCoordinate (input : AxisTraceInput) : Nat :=
  let (plan, coordinate, added) := input
  let start := symmetricPad plan.foldedLast (finalAxisMargin plan.foldedLast) coordinate
  let restored := plan.steps.foldl restoreCoordinateStep (start, added)
  evenWidthDecode plan.sourceLast restored.1

theorem restoreTraceCoordinate_eq (input : AxisTraceInput) : restoreTraceCoordinate input = (runAxisTrace input).1 := by
  have localEq (steps : List FoldStep) (state : AxisTraceState) :
      (steps.foldl restoreCoordinateStep (state.1, state.2.1)).1 = (steps.foldl recordAxisTrace state).1 := by
    induction steps generalizing state with
    | nil => rfl
    | cons step steps ih => exact ih (recordAxisTrace state step)
  rcases input with ⟨plan, coordinate, added⟩
  exact congrArg (evenWidthDecode plan.sourceLast)
    (localEq plan.steps (symmetricPad plan.foldedLast (finalAxisMargin plan.foldedLast) coordinate, added, []))

theorem restoreCoordinateStep_bounds (state : Nat × List Nat) (step : FoldStep) :
    (restoreCoordinateStep state step).1 ≤ step.originalLast ∧
      (restoreCoordinateStep state step).2.length ≤ state.2.length := by
  have bounds := recordAxisTrace_bounds (state.1, state.2, []) step
  exact ⟨bounds.1, bounds.2.1⟩

ptime_source_postcondition restoreCoordinateStep using restoreCoordinateStep_bounds

theorem restoreTraceCoordinate_width (input : AxisTraceInput) :
    PTime.SourceMeasurement.natBits (restoreTraceCoordinate input) ≤ PTime.SourceMeasurement.natBits input.1.sourceLast :=
  PTime.Number.BinaryNat.bitLength_mono (by
    simp only [PTime.Number.BinaryNat.toNat_ofNat]
    rcases input with ⟨plan, coordinate, added⟩
    exact min_le_left ..)

ptime_source_postcondition restoreTraceCoordinate using restoreTraceCoordinate_width

@[simp] def gridBoundsOfPlan (plan : SquarePlan) : List Nat :=
  let steps := plan.steps
  7 :: 7 :: ((steps.map fun _ => 7) ++ (steps.map fun _ => 7))

def gridBounds (x : Tucker.Instance) : List Nat := gridBoundsOfPlan (squarePlan x)

def decodeSlots : List Nat → Bits → List Nat
  | [], _ => []
  | _ :: rest, bits => unsigned (bits.take 3) :: decodeSlots rest (bits.drop 3)

def axisTraces (plan : SquarePlan) (point : List Nat) : (Nat × List Decoration) × (Nat × List Decoration) :=
  let added := point.drop 2
  let count := plan.steps.length
  let x := applyAxisPlan plan (point[0]?.getD 0) (added.take count)
  let y := applyAxisPlan plan (point[1]?.getD 0) (added.drop count)
  (x, y)

def decodePlannedPoint (plan : SquarePlan) (ticks : List Unit) (bits : Bits) : Bits :=
  let point := decodeSlots (gridBoundsOfPlan plan) bits
  let added := point.drop 2
  let count := plan.steps.length
  let u := restoreTraceCoordinate (plan, point[0]?.getD 0, added.take count)
  let v := restoreTraceCoordinate (plan, point[1]?.getD 0, added.drop count)
  GridCoordinates.encode ticks [u, v]

def decodePoint (x : Tucker.Instance) (bits : Bits) : Bits :=
  decodePlannedPoint (squarePlan x) (GridCoordinates.slotTicks x.bounds) bits

theorem decodePoint_eq_traces (x : Tucker.Instance) (bits : Bits) :
    decodePoint x bits =
      let traces := axisTraces (squarePlan x) (decodeSlots (gridBounds x) bits)
      GridCoordinates.encode (GridCoordinates.slotTicks x.bounds) [traces.1.1, traces.2.1] := by
  simp only [decodePoint, decodePlannedPoint, restoreTraceCoordinate_eq, runAxisTrace_eq, axisTraces, gridBounds]

def labelBits (input : Tucker.Instance × Bits) : Bits :=
  let (x, bits) := input
  let traces := axisTraces (squarePlan x) (decodeSlots (gridBounds x) bits)
  let coordinates := GridCoordinates.encode (GridCoordinates.slotTicks x.bounds) [traces.1.1, traces.2.1]
  let original := x.labeling.eval coordinates
  (traces.1.2 ++ traces.2.2).foldr decorate original

theorem traceAxis_decode (steps : List FoldStep) (p : AxisPoint Unit) :
    (traceAxis steps p).1 = (decodeSymmetricAxis steps p).1 := by
  induction steps generalizing p with
  | nil => rfl
  | cons step more ih =>
    simp only [traceAxis, unpackTracePoint_eq]
    exact ih (symmetricFoldSample step (unpackAxis p))

theorem traceAxis_length (steps : List FoldStep) (p : AxisPoint Unit) : (traceAxis steps p).2.length = steps.length := by
  induction steps generalizing p with
  | nil => rfl
  | cons step more ih => simp [traceAxis, ih]

theorem decodeSlots_length (bounds : List Nat) (bits : Bits) : (decodeSlots bounds bits).length = bounds.length := by
  induction bounds generalizing bits with
  | nil => rfl
  | cons _ rest ih => simp [decodeSlots, ih]

theorem decodePoint_length (x : Tucker.Instance) (bits : Bits) :
    (decodePoint x bits).length = 2 * (GridCoordinates.slotTicks x.bounds).length := by
  simp [decodePoint, decodePlannedPoint, GridCoordinates.encode_length]

theorem decodePlannedPoint_length (plan : SquarePlan) (ticks : List Unit) (bits : Bits) :
    (decodePlannedPoint plan ticks bits).length = 2 * ticks.length := by
  simp [decodePlannedPoint, GridCoordinates.encode_length]

theorem decorate_length (decoration : Decoration) (label : Bits) : (decorate decoration label).length = label.length + 1 := by
  simp only [decorate, List.length_cons]
  split <;> simp

ptime_source_postcondition traceAxis using traceAxis_length
ptime_source_postcondition decodeSlots using decodeSlots_length
ptime_source_postcondition decodePoint using decodePoint_length
ptime_source_postcondition decodePlannedPoint using decodePlannedPoint_length
ptime_source_postcondition decorate using decorate_length

theorem applyAxisPlan_bounds (plan : SquarePlan) (coordinate : Nat) (added : List Nat) :
    (applyAxisPlan plan coordinate added).1 ≤ plan.sourceLast ∧
      (applyAxisPlan plan coordinate added).2.length = plan.steps.length := by
  exact ⟨min_le_left .., traceAxis_length _ _⟩

ptime_source_postcondition applyAxisPlan using applyAxisPlan_bounds

theorem runAxisTrace_bounds (input : AxisTraceInput) :
    (runAxisTrace input).1 ≤ input.1.sourceLast ∧ (runAxisTrace input).2.length = input.1.steps.length := by
  rw [runAxisTrace_eq]
  exact applyAxisPlan_bounds ..

ptime_source_postcondition runAxisTrace using runAxisTrace_bounds

theorem decorations_length (decoration : List Decoration) (label : Bits) :
    (decoration.foldr decorate label).length = decoration.length + label.length := by
  induction decoration with
  | nil => simp
  | cons _ more ih => simp [decorate_length, ih]; omega

/-- An outer cap fixes every later sign, so it can fill the remaining ports directly. -/
def replayDecorations (label : Bits) : List Decoration → Bits
  | [] => label
  | head :: rest => head.direction ::
    if head.cap then (rest.map fun _ => head.direction) ++ (label.map fun _ => head.direction)
    else replayDecorations label rest

theorem replayDecorations_eq (label : Bits) (decorations : List Decoration) :
    replayDecorations label decorations = decorations.foldr decorate label := by
  induction decorations with
  | nil => rfl
  | cons head rest ih =>
    by_cases cap : head.cap = true
    · simp [replayDecorations, decorate, cap, List.map_const', decorations_length]
    · simp [replayDecorations, decorate, cap, ih]

theorem replayDecorations_length (label : Bits) (decorations : List Decoration) :
    (replayDecorations label decorations).length = decorations.length + label.length := by
  rw [replayDecorations_eq, decorations_length]

ptime_source_postcondition replayDecorations using replayDecorations_length

def axisIndex {Axis : Type} (index : Axis → Nat) : (steps : List FoldStep) → FoldedAxes Axis steps → Nat
  | [], axis => index axis
  | _ :: _, none => 0
  | _ :: more, some axis => axisIndex index more axis + 1

theorem axisIndex_fits {Axis : Type} {index : Axis → Nat} {width : Nat} (fits : ∀ axis, index axis < width)
    (steps : List FoldStep) (axis : FoldedAxes Axis steps) : axisIndex index steps axis < steps.length + width := by
  induction steps with
  | nil => simpa [axisIndex] using fits axis
  | cons _ more ih =>
    cases axis with
    | none => simp [axisIndex]
    | some axis =>
      have bound := ih axis
      simp only [axisIndex, List.length_cons]
      omega

theorem traceAxis_label {Axis : Type} (index : Axis → Nat) (base : Nat → Bits) {width : Nat}
    (size : ∀ coordinate, (base coordinate).length = width) (fits : ∀ axis, index axis < width)
    (steps : List FoldStep) (p : AxisPoint Unit) (axis : FoldedAxes Axis steps) :
    let trace := traceAxis steps p
    ((trace.2.foldr decorate (base trace.1))[axisIndex index steps axis]?).getD false =
      symmetricAxisLabel (fun q a => (base q.1)[index a]?.getD false) steps p axis := by
  induction steps generalizing p with
  | nil => rfl
  | cons step more ih =>
    let unfolded := symmetricFoldSample step (unpackAxis p)
    let trace := traceAxis more unfolded
    let label := trace.2.foldr decorate (base trace.1)
    simp only [traceAxis, unpackTracePoint_eq]
    cases axis with
    | none => rfl
    | some axis =>
      have axisFits : axisIndex index more axis < label.length := by
        simp only [label, decorations_length, size, trace, traceAxis_length]
        exact axisIndex_fits fits more axis
      let decorated := decorate ⟨snakeCap step.chunk (unpackAxis p).1, snakeDirection step.chunk (unpackAxis p).1⟩ label
      change (decorated[axisIndex index more axis + 1]?).getD false =
        symmetricFoldLabels step (symmetricAxisLabel (fun q a => (base q.1)[index a]?.getD false) more)
          (unpackAxis p) (some axis)
      cases cap : snakeCap step.chunk (unpackAxis p).1 with
      | false =>
        simp only [decorated, decorate, cap, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ, symmetricFoldLabels,
          foldLabels]
        exact ih unfolded axis
      | true =>
        simp only [decorated, decorate, cap, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_map,
          List.getElem?_eq_getElem axisFits, Option.map_some, Option.getD_some, symmetricFoldLabels, foldLabels]

theorem labelBits_length (x : Tucker.Instance) (bits : Bits) (width : x.labeling.outputWidth = 2) :
    (labelBits (x, bits)).length = (gridBounds x).length := by
  simp [labelBits, decorations_length, axisTraces, applyAxisPlan, traceAxis_length, gridBounds, width]
  omega

end TFNP.StrongTuckerFolding
