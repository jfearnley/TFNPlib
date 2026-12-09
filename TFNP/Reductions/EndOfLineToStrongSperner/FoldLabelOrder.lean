import TFNP.Reductions.EndOfLineToStrongSperner.FoldedLabelProgram

/-! # Enumerate the nested fold axes in certificate order -/

namespace TFNP.PlanarPath

variable {Axis Other : Type}

def axisOrder (base : List Axis) : (steps : List FoldStep) → List (FoldedAxes Axis steps)
  | [] => base
  | _::tail => none :: (axisOrder base tail).map some

theorem axisOrder_length (base : List Axis) (steps : List FoldStep) :
    (axisOrder base steps).length = steps.length+base.length := by
  induction steps with
  | nil => exact (Nat.zero_add _).symm
  | cons step rest ih =>
    change (none :: (axisOrder base rest).map some).length = (step::rest).length + base.length
    simp only [List.length_cons,List.length_map,ih]
    omega

theorem axisOrder_complete (base : List Axis) (listed : ∀ a, a ∈ base) (steps : List FoldStep)
    (a : FoldedAxes Axis steps) : a ∈ axisOrder base steps := by
  induction steps with
  | nil => exact listed a
  | cons step rest ih =>
    change Option (FoldedAxes Axis rest) at a
    cases a with
    | none => exact List.mem_cons_self ..
    | some b => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih b))

/-- Access a coordinate by the same recursive index used to access its label. -/
def foldedCoordinate (base : Nat × Other → Axis → Nat) :
    (steps : List FoldStep) → AxisPoint Other → FoldedAxes Axis steps → Nat
  | [],p,a => base (p.1,p.2.2) a
  | _::_,p,none => p.2.1.headD 0
  | _::rest,p,some i => foldedCoordinate base rest (p.1,p.2.1.tail,p.2.2) i

def inwardCap (base : Nat × Other → Axis → Nat) : FoldCap Other Axis :=
  fun steps p a => foldedCoordinate base steps (p.1.x,p.2.1,p.2.2) a == 0

theorem axisOrder_coordinates (base : List Axis) (coordinate : Nat × Other → Axis → Nat)
    (steps : List FoldStep) (p : AxisPoint Other) (length : p.2.1.length = steps.length) :
    (axisOrder base steps).map (foldedCoordinate coordinate steps p) =
      p.2.1 ++ base.map (coordinate (p.1,p.2.2)) := by
  induction steps generalizing p with
  | nil =>
    have empty : p.2.1 = [] := List.length_eq_zero_iff.mp length
    change base.map (coordinate (p.1,p.2.2)) = _
    rw [empty,List.nil_append]
  | cons step rest ih =>
    rcases p with ⟨x,coords,other⟩
    cases coords with
    | nil => contradiction
    | cons first remaining =>
      have within : remaining.length = rest.length := by simpa only [List.length_cons,Nat.succ.injEq] using length
      let f : Option (FoldedAxes Axis rest) → Nat :=
        fun a => foldedCoordinate coordinate (step::rest) (x,first::remaining,other) a
      change List.map f (none :: (axisOrder base rest).map some) = _
      rw [List.map_cons,List.map_map]
      change first :: (axisOrder base rest).map (foldedCoordinate coordinate rest (x,remaining,other)) = _
      rw [ih _ within]
      rfl

theorem axisOrder_foldLabels (base : List Axis) (old : AxisPoint Other → Axis → Bool) (cap : FoldCap Other Axis)
    (step : FoldStep) (tail : List FoldStep) (p : AxisPoint Other) :
    (axisOrder base (step::tail)).map (foldedAxisLabel old cap (step::tail) p) =
      snakeDirection step.chunk (unpackAxis p).1 ::
        (if snakeCap step.chunk (unpackAxis p).1 then (axisOrder base tail).map (cap tail (unpackAxis p))
        else (axisOrder base tail).map (foldedAxisLabel old cap tail (clippedFoldSample step (unpackAxis p)))) := by
  let f : Option (FoldedAxes Axis tail) → Bool := fun a => foldedAxisLabel old cap (step::tail) p a
  change List.map f (none :: (axisOrder base tail).map some) = _
  rw [List.map_cons,List.map_map]
  by_cases onCap : snakeCap step.chunk (unpackAxis p).1 = true
  · simp [f,foldedAxisLabel,clippedFoldLabels,foldLabels,onCap,Function.comp_def]
  · simp [f,foldedAxisLabel,clippedFoldLabels,foldLabels,clippedFoldSample,onCap,Function.comp_def]

/-- A single backward scan of the recorded frames evaluates all signs in
axis order. The cap constructor needs the face coordinate and older axes. -/
theorem axisOrder_replay (base : List Axis) (old : AxisPoint Other → Axis → Bool)
    (cap : FoldCap Other Axis) (fill : Nat → List Nat → PTime.Encoding.Bits) (other : Other)
    (capOrder : ∀ (steps : List FoldStep) (point : GridPoint) (aux : List Nat), aux.length = steps.length →
      (axisOrder base steps).map (cap steps (point,aux,other)) = fill point.x aux)
    (steps : List FoldStep) (axis : Nat) (aux : List Nat) (length : aux.length = steps.length) :
    let record := recordAxis (axis,aux,steps)
    let initial := base.map (old (record.1,record.2.1,other))
    record.2.2.foldl (fun signs frame => frame.direction ::
        (if frame.capped then fill frame.coordinate frame.older else signs)) initial =
      (axisOrder base steps).map (foldedAxisLabel old cap steps (axis,aux,other)) := by
  induction steps generalizing axis aux with
  | nil => rfl
  | cons step steps ih =>
    let point : GridPoint := ⟨axis,aux.headD 0⟩
    let next := min step.originalLast (snakeDecode step.chunk point)
    have tailLength : aux.tail.length = steps.length := by
      rw [List.length_tail,length,List.length_cons]
      omega
    have history := recordAxis_step axis aux step steps
    change (recordAxis (axis,aux,step::steps)).2.2 = (recordAxis (next,aux.tail,steps)).2.2 ++ _ at history
    have position := recordAxis_point axis aux (step::steps)
    have innerPosition := recordAxis_point next aux.tail steps
    change ((recordAxis (axis,aux,step::steps)).1,(recordAxis (axis,aux,step::steps)).2.1) =
      restoreAxis steps (next,aux.tail) at position
    dsimp only
    rw [history,List.foldl_append]
    have samePoint : ((recordAxis (axis,aux,step::steps)).1,(recordAxis (axis,aux,step::steps)).2.1) =
        ((recordAxis (next,aux.tail,steps)).1,(recordAxis (next,aux.tail,steps)).2.1) :=
      position.trans innerPosition.symm
    have sameInput : ((recordAxis (axis,aux,step::steps)).1,(recordAxis (axis,aux,step::steps)).2.1,other) =
        ((recordAxis (next,aux.tail,steps)).1,(recordAxis (next,aux.tail,steps)).2.1,other) :=
      congrArg (fun p : Nat × List Nat => (p.1,p.2,other)) samePoint
    rw [sameInput]
    have replay := ih next aux.tail tailLength
    dsimp only at replay
    rw [replay,axisOrder_foldLabels]
    change snakeDirection step.chunk point :: (if snakeCap step.chunk point then fill axis aux.tail else _) =
      snakeDirection step.chunk point :: (if snakeCap step.chunk point then
        (axisOrder base steps).map (cap steps (point,aux.tail,other)) else _)
    rw [capOrder steps point aux.tail tailLength]
    rfl

end TFNP.PlanarPath
