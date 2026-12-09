import TFNP.Reductions.EndOfLineToStrongSperner.FoldLabelOrder

/-! # Boundary signs survive each axis fold and the final padding -/

namespace TFNP.PlanarPath

variable {Axis Other : Type}

/-- The last index of one coordinate in a folded grid. The base function
distinguishes the coordinate being folded from the unchanged coordinates. -/
def foldedLimit (base : Nat → Axis → Nat) :
    (steps : List FoldStep) → Nat → FoldedAxes Axis steps → Nat
  | [], width, a => base width a
  | _::_, _, none => 7
  | _::tail, width, some a => foldedLimit base tail width a

theorem foldedLimit_positive (top : Nat → Axis → Nat) (width : Nat) (steps : List FoldStep)
    (positive : ∀ a, 0 < top width a) (a : FoldedAxes Axis steps) :
    0 < foldedLimit top steps width a := by
  induction steps with
  | nil => exact positive a
  | cons step rest ih =>
    change Option (FoldedAxes Axis rest) at a
    cases a with
    | none => exact (show 0 < (7 : Nat) by decide)
    | some a => exact ih a

theorem axisOrder_limits (base : List Axis) (top : Nat → Axis → Nat) (steps : List FoldStep) (width : Nat) :
    (axisOrder base steps).map (foldedLimit top steps width) =
      List.replicate steps.length 7 ++ base.map (top width) := by
  induction steps with
  | nil => rfl
  | cons step rest ih =>
    let limit : Option (FoldedAxes Axis rest) → Nat := fun a => foldedLimit top (step::rest) width a
    change List.map limit (none :: (axisOrder base rest).map some) = _
    rw [List.map_cons,List.map_map]
    change 7 :: (axisOrder base rest).map (foldedLimit top rest width) = _
    rw [ih]
    rfl

private theorem restore_faces (coordinate : Nat × Other → Axis → Nat) (top : Nat → Axis → Nat)
    (newFirst : ∀ a (x y : Nat) (other : Other),
      coordinate (x,other) a = (if top 0 a = 0 then x else coordinate (y,other) a))
    (widthRule : ∀ a w, top w a = (if top 0 a = 0 then w else top 0 a))
    (step : FoldStep) (side : 3 ≤ step.chunk) (original : step.originalLast ≤ 3*step.chunk)
    (p : GridPoint) (aux : List Nat) (value : Other) (off : snakeCap step.chunk p = false)
    (steps : List FoldStep) (a : FoldedAxes Axis steps) :
    let old := foldedCoordinate coordinate steps (p.x,aux,value) a
    let new := foldedCoordinate coordinate steps (min step.originalLast (snakeDecode step.chunk p),aux,value) a
    (old = 0 → new = 0) ∧
      (old = foldedLimit top steps (step.chunk+2) a → new = foldedLimit top steps step.originalLast a) := by
  induction steps generalizing aux with
  | nil =>
    dsimp only [foldedCoordinate,foldedLimit]
    by_cases affected : top 0 a = 0
    · have before := newFirst a p.x 0 value
      have after := newFirst a (min step.originalLast (snakeDecode step.chunk p)) 0 value
      simp only [affected,↓reduceIte] at before after
      rw [before,after,widthRule a (step.chunk+2),widthRule a step.originalLast,
        ite_eq_left affected,ite_eq_left affected]
      constructor
      · intro h
        rcases p with ⟨x,y⟩
        change x = 0 at h
        subst x
        exact clippedFold_left step y off
      · intro h
        rcases p with ⟨x,y⟩
        change x = step.chunk+2 at h
        subst x
        exact clippedFold_right step y side original off
    · have stays := newFirst a (min step.originalLast (snakeDecode step.chunk p)) p.x value
      rw [ite_eq_right affected] at stays
      rw [stays,widthRule a (step.chunk+2),widthRule a step.originalLast,
        ite_eq_right affected,ite_eq_right affected]
      exact ⟨id,id⟩
  | cons _ rest ih =>
    change Option (FoldedAxes Axis rest) at a
    cases a with
    | none => exact ⟨id,id⟩
    | some a => exact ih aux.tail a

theorem foldedAxisLabel_faces (coordinate : Nat × Other → Axis → Nat) (top : Nat → Axis → Nat)
    (old : AxisPoint Other → Axis → Bool) (first last : Nat) (steps : List FoldStep)
    (chain : FoldChain first last steps)
    (newFirst : ∀ a (x y : Nat) (other : Other),
      coordinate (x,other) a = (if top 0 a = 0 then x else coordinate (y,other) a))
    (widthRule : ∀ a w, top w a = (if top 0 a = 0 then w else top 0 a))
    (oldFaces : ∀ p a,
      (coordinate (p.1,p.2.2) a = 0 → old p a = true) ∧
      (coordinate (p.1,p.2.2) a = top last a → old p a = false))
    (p : AxisPoint Other) (a : FoldedAxes Axis steps) :
    (foldedCoordinate coordinate steps p a = 0 →
      foldedAxisLabel old (inwardCap coordinate) steps p a = true) ∧
    (foldedCoordinate coordinate steps p a = foldedLimit top steps first a →
      foldedAxisLabel old (inwardCap coordinate) steps p a = false) := by
  induction steps generalizing first p with
  | nil =>
    change first = last at chain
    subst first
    exact oldFaces p a
  | cons step rest ih =>
    obtain ⟨rfl,side,original,tail⟩ : first = step.chunk+2 ∧ 3 ≤ step.chunk ∧ step.originalLast ≤ 3*step.chunk ∧
        FoldChain step.originalLast last rest := chain
    rcases p with ⟨x,aux,value⟩
    let point : GridPoint := ⟨x,aux.headD 0⟩
    change Option (FoldedAxes Axis rest) at a
    cases a with
    | none =>
      constructor <;> intro h
      · change aux.headD 0 = 0 at h
        change snakeDirection step.chunk ⟨x,aux.headD 0⟩ = true
        rw [h]; exact (snakeBoundary_new _ _).1
      · change aux.headD 0 = 7 at h
        change snakeDirection step.chunk ⟨x,aux.headD 0⟩ = false
        rw [h]; exact (snakeBoundary_new _ _).2
    | some a =>
      let restored : AxisPoint Other :=
        (min step.originalLast (snakeDecode step.chunk point),aux.tail,value)
      have wider := ih step.originalLast tail restored a
      have topPos := foldedLimit_positive top (step.chunk+2) rest (by
        intro a
        rw [widthRule a (step.chunk+2)]
        split <;> omega) a
      change
        (foldedCoordinate coordinate rest (x,aux.tail,value) a = 0 →
          (if snakeCap step.chunk point then foldedCoordinate coordinate rest (x,aux.tail,value) a == 0
            else foldedAxisLabel old (inwardCap coordinate) rest restored a) = true) ∧
        (foldedCoordinate coordinate rest (x,aux.tail,value) a = foldedLimit top rest (step.chunk+2) a →
          (if snakeCap step.chunk point then foldedCoordinate coordinate rest (x,aux.tail,value) a == 0
            else foldedAxisLabel old (inwardCap coordinate) rest restored a) = false)
      by_cases cap : snakeCap step.chunk point = true
      · constructor
        · intro h; simp [cap,h]
        · intro h; simp [cap,h,Nat.ne_of_gt topPos]
      · simp only [cap]
        have off : snakeCap step.chunk point = false := by simpa using cap
        have faces := restore_faces coordinate top newFirst widthRule step side original point aux.tail value off rest a
        exact ⟨fun h => wider.1 (faces.1 h),fun h => wider.2 (faces.2 h)⟩

end TFNP.PlanarPath
