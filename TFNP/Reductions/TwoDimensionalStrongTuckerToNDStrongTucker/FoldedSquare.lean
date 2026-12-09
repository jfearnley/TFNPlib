import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldedAxis

/-! # Lifting solutions through folds of both axes -/

namespace TFNP.PlanarPath

abbrev FoldedSquare := AxisPoint (Nat × List Nat)

def swapFoldedSquare (p : FoldedSquare) : AxisPoint Nat := (p.2.2.1, p.2.2.2, p.1)

def foldSquareLabel {Axis : Type} (label : Nat × Nat → Axis → Bool) (steps : List FoldStep) :
    FoldedSquare → FoldedAxes (FoldedAxes Axis steps) steps → Bool :=
  symmetricAxisLabel (fun p => symmetricAxisLabel (fun q a => label (q.2.2, q.1) a) steps (swapFoldedSquare p)) steps

def decodeSquare (steps : List FoldStep) (p : FoldedSquare) : Nat × Nat :=
  let x := decodeSymmetricAxis steps p
  let y := decodeSymmetricAxis steps (swapFoldedSquare x)
  (x.1, y.1)

theorem decodeSymmetricAxis_payload {Other : Type} (steps : List FoldStep) (p : AxisPoint Other) :
    (decodeSymmetricAxis steps p).2.2 = p.2.2 := by
  induction steps generalizing p with
  | nil => rfl
  | cons step rest ih =>
    change (decodeSymmetricAxis rest (symmetricFoldSample step (unpackAxis p))).2.2 = p.2.2
    rw [ih]
    rfl

theorem decodeSymmetricAxis_coordinate {Other : Type} (steps : List FoldStep) (p : AxisPoint Other) :
    (decodeSymmetricAxis steps p).1 = (decodeSymmetricAxis steps (p.1, p.2.1, ())).1 := by
  induction steps generalizing p with
  | nil => rfl
  | cons step rest ih =>
    change (decodeSymmetricAxis rest (symmetricFoldSample step (unpackAxis p))).1 = _
    rw [ih]
    rfl

theorem symmetricAxisLabel_payload {Other Axis : Type} (label : Nat → Other → Axis → Bool)
    (steps : List FoldStep) (p : AxisPoint Other) (axis : FoldedAxes Axis steps) :
    symmetricAxisLabel (fun q => label q.1 q.2.2) steps p axis =
      symmetricAxisLabel (fun (q : AxisPoint Unit) => label q.1 p.2.2) steps (p.1, p.2.1, ()) axis := by
  induction steps generalizing p with
  | nil => rfl
  | cons step rest ih =>
    cases axis with
    | none => rfl
    | some axis =>
      let stripped : AxisPoint Unit := (p.1, p.2.1, ())
      change _ = symmetricAxisLabel (fun q => label q.1 p.2.2) (step :: rest) stripped (some axis)
      have same : (unpackAxis stripped).1 = (unpackAxis p).1 := rfl
      simp only [symmetricAxisLabel, symmetricFoldLabels, foldLabels, same]
      cases snakeCap step.chunk (unpackAxis p).1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (symmetricFoldSample step (unpackAxis p)) axis
      · simp only [↓reduceIte]

theorem foldSquareLabel_recovers {Axis : Type} (label : Nat × Nat → Axis → Bool)
    {first last : Nat} {steps : List FoldStep} (chain : SymmetricFoldChain first last steps)
    (points : List FoldedSquare)
    (xFits : ∀ p ∈ points, foldBounds last steps.length p)
    (yFits : ∀ p ∈ points, foldBounds last steps.length (swapFoldedSquare p))
    (xNear : ∀ p ∈ points, ∀ q ∈ points, foldNear p q)
    (yNear : ∀ p ∈ points, ∀ q ∈ points, foldNear (swapFoldedSquare p) (swapFoldedSquare q))
    (cover : signCovering (foldSquareLabel label steps) points) :
    let plane := points.map (decodeSquare steps)
    signCovering label plane ∧
      (∀ p ∈ plane, p.1 ≤ first ∧ p.2 ≤ first) ∧
      (∀ p ∈ plane, ∀ q ∈ plane, p.1 ≤ q.1 + 1 ∧ p.2 ≤ q.2 + 1) := by
  let onY := fun (q : AxisPoint Nat) a => label (q.2.2, q.1) a
  let xPoints := points.map (decodeSymmetricAxis steps)
  let yPoints := xPoints.map swapFoldedSquare
  obtain ⟨yCover, xBounds, xClose⟩ := symmetricAxisLabel_recovers
    (fun p => symmetricAxisLabel onY steps (swapFoldedSquare p)) chain points xFits xNear cover
  have yBounds (p : AxisPoint Nat) (mem : p ∈ yPoints) : foldBounds last steps.length p := by
    obtain ⟨decoded, hd, rfl⟩ := List.mem_map.mp mem
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hd
    simpa only [foldBounds, swapFoldedSquare, decodeSymmetricAxis_payload] using yFits source hs
  have yClose (p : AxisPoint Nat) (hp : p ∈ yPoints) (q : AxisPoint Nat) (hq : q ∈ yPoints) : foldNear p q := by
    obtain ⟨xp, hxp, rfl⟩ := List.mem_map.mp hp
    obtain ⟨xq, hxq, rfl⟩ := List.mem_map.mp hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hxp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hxq
    simpa only [foldNear, swapFoldedSquare, decodeSymmetricAxis_payload] using yNear a ha b hb
  have routed : signCovering (symmetricAxisLabel onY steps) yPoints := by
    intro axis
    obtain ⟨⟨p, hp, yes⟩, q, hq, no⟩ := yCover axis
    exact ⟨⟨swapFoldedSquare p, List.mem_map_of_mem hp, yes⟩, swapFoldedSquare q, List.mem_map_of_mem hq, no⟩
  obtain ⟨signs, bounds, close⟩ := symmetricAxisLabel_recovers onY chain yPoints yBounds yClose routed
  let decoded := yPoints.map (decodeSymmetricAxis steps)
  let project (q : AxisPoint Nat) : Nat × Nat := (q.2.2, q.1)
  have plane : decoded.map project = points.map (decodeSquare steps) := by
    simp only [decoded, yPoints, xPoints, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro q _
    change ((decodeSymmetricAxis steps (swapFoldedSquare (decodeSymmetricAxis steps q))).2.2,
      (decodeSymmetricAxis steps (swapFoldedSquare (decodeSymmetricAxis steps q))).1) =
      ((decodeSymmetricAxis steps q).1, (decodeSymmetricAxis steps (swapFoldedSquare (decodeSymmetricAxis steps q))).1)
    rw [decodeSymmetricAxis_payload]
    rfl
  have source (q : AxisPoint Nat) (mem : q ∈ decoded) : ∃ p ∈ xPoints, q.2.2 = p.1 := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact ⟨p, hp, decodeSymmetricAxis_payload steps _⟩
  dsimp only
  rw [← plane]
  refine ⟨?_, ?_, ?_⟩
  · intro axis
    obtain ⟨⟨p, hp, yes⟩, q, hq, no⟩ := signs axis
    exact ⟨⟨project p, List.mem_map_of_mem hp, yes⟩, project q, List.mem_map_of_mem hq, no⟩
  · intro p mem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    obtain ⟨b, hb, eq⟩ := source a ha
    exact ⟨by simpa only [project, eq] using (xBounds b hb).1, (bounds a ha).1⟩
  · intro p hp q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    obtain ⟨u, hu, ea⟩ := source a ha
    obtain ⟨v, hv, eb⟩ := source b hb
    exact ⟨by simpa only [project, ea, eb] using (xClose u hu v hv).1, (close a ha b hb).1⟩

def squareEdge (last : Nat) (p : Nat × Nat) : Prop := p.1 = 0 ∨ p.1 = last ∨ p.2 = 0 ∨ p.2 = last

def stripEdge (last : Nat) (p : Nat × List Nat) : Prop := p.1 = 0 ∨ p.1 = last ∨ 0 ∈ p.2 ∨ 7 ∈ p.2

def reflectStrip (last : Nat) (p : Nat × List Nat) : Nat × List Nat := (last - p.1, p.2.map (7 - ·))

theorem foldSquareLabel_boundary_recovers {Axis : Type} (label : Nat × Nat → Axis → Bool)
    {first last : Nat} {steps : List FoldStep} (chain : SymmetricFoldChain first last steps) (p : FoldedSquare)
    (xFits : foldBounds last steps.length p) (yFits : foldBounds last steps.length (swapFoldedSquare p))
    (edge : onFoldedBoundary last (stripEdge last) p) (axis : FoldedAxes (FoldedAxes Axis steps) steps)
    (mismatch : foldSquareLabel label steps (reflectFoldedAxis last (reflectStrip last) p) axis ≠
      !(foldSquareLabel label steps p axis)) :
    let q := decodeSquare steps p
    q.1 ≤ first ∧ q.2 ≤ first ∧ squareEdge first q ∧
      decodeSquare steps (reflectFoldedAxis last (reflectStrip last) p) = (first - q.1, first - q.2) ∧
      ∃ a, label (first - q.1, first - q.2) a ≠ !(label q a) := by
  let onY := fun (q : AxisPoint Nat) a => label (q.2.2, q.1) a
  let px := decodeSymmetricAxis steps p
  let swapped := swapFoldedSquare px
  let py := decodeSymmetricAxis steps swapped
  obtain ⟨boundX, edgeX, reflectX, axisY, mismatchY⟩ := symmetricAxisLabel_boundary_recovers
    (fun p => symmetricAxisLabel onY steps (swapFoldedSquare p)) (reflectStrip last) (stripEdge last)
    chain p axis xFits edge mismatch
  change foldBounds first 0 px at boundX
  change onFoldedBoundary first (stripEdge last) px at edgeX
  change decodeSymmetricAxis steps (reflectFoldedAxis last (reflectStrip last) p) =
    reflectFoldedAxis first (reflectStrip last) px at reflectX
  have fitsY : foldBounds last steps.length swapped := by
    simpa only [swapped, px, foldBounds, swapFoldedSquare, decodeSymmetricAxis_payload] using yFits
  have emptyX : px.2.1 = [] := List.length_eq_zero_iff.mp boundX.2.1
  have edgeY : onFoldedBoundary last (fun x => x = 0 ∨ x = first) swapped := by
    simp only [onFoldedBoundary, emptyX, List.not_mem_nil, stripEdge] at edgeX
    simp only [onFoldedBoundary, swapped, swapFoldedSquare]
    tauto
  change symmetricAxisLabel onY steps (reflectFoldedAxis last (first - ·) swapped) axisY ≠
    !(symmetricAxisLabel onY steps swapped axisY) at mismatchY
  obtain ⟨boundY, edge', reflectY, base, differs⟩ := symmetricAxisLabel_boundary_recovers onY (first - ·)
    (fun x => x = 0 ∨ x = first) chain swapped axisY fitsY edgeY mismatchY
  change foldBounds first 0 py at boundY
  change onFoldedBoundary first (fun x => x = 0 ∨ x = first) py at edge'
  change decodeSymmetricAxis steps (reflectFoldedAxis last (first - ·) swapped) =
    reflectFoldedAxis first (first - ·) py at reflectY
  have emptyY : py.2.1 = [] := List.length_eq_zero_iff.mp boundY.2.1
  have payload : py.2.2 = px.1 := decodeSymmetricAxis_payload steps swapped
  change px.1 ≤ first ∧ py.1 ≤ first ∧ squareEdge first (px.1, py.1) ∧ _
  refine ⟨boundX.1, boundY.1, ?_, ?_, base, ?_⟩
  · simp only [onFoldedBoundary, emptyY, List.not_mem_nil, payload] at edge'
    simp only [squareEdge]
    tauto
  · unfold decodeSquare
    rw [reflectX]
    change (first - px.1, (decodeSymmetricAxis steps (reflectFoldedAxis last (first - ·) swapped)).1) = _
    rw [reflectY]
    rfl
  · change label (first - py.2.2, first - py.1) base ≠ !(label (py.2.2, py.1) base) at differs
    change label (first - px.1, first - py.1) base ≠ !(label (px.1, py.1) base)
    rwa [payload] at differs

end TFNP.PlanarPath
