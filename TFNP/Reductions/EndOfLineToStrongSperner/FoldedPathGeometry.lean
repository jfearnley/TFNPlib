import TFNP.Reductions.EndOfLineToStrongSperner.FoldFaces

/-! # Relate the executable folded path label to two successive axis folds -/

namespace TFNP.PlanarPath

def planarAxes : List Bool := [false,true]

def baseCoordinate (p : Nat × Nat) (axis : Bool) : Nat :=
  if axis then p.2 else p.1

def xFoldSign (x : EndOfLine.Instance) (steps : List FoldStep) :
    AxisPoint Nat → FoldedAxes Bool steps → Bool :=
  foldedAxisLabel (fun p axis => refinedPathSign (x,⟨p.1,p.2.2⟩,axis)) (inwardCap baseCoordinate) steps

def yCapCoordinate (steps : List FoldStep) (p : Nat × (Nat × List Nat))
    (axis : FoldedAxes Bool steps) : Nat :=
  foldedCoordinate baseCoordinate steps (p.2.1,p.2.2,p.1) axis

def foldedPathSign (x : EndOfLine.Instance) (steps : List FoldStep) :
    AxisPoint (Nat × List Nat) → FoldedAxes (FoldedAxes Bool steps) steps → Bool :=
  foldedAxisLabel (fun p => xFoldSign x steps (p.2.2.1,p.2.2.2,p.1))
    (inwardCap (yCapCoordinate steps)) steps

def swapCoordinates (p : AxisPoint (Nat × List Nat)) : AxisPoint Nat :=
  (p.2.2.1,p.2.2.2,p.1)

def planeOfAxis (p : AxisPoint Nat) : GridPoint := ⟨p.1,p.2.2⟩

def planarLimit (hy wx : Nat) (axis : Bool) : Nat := if axis then hy else wx

def yFoldLimit (steps : List FoldStep) (wx hy : Nat) (axis : FoldedAxes Bool steps) : Nat :=
  foldedLimit (fun w => planarLimit hy w) steps wx axis

private theorem yCap_rule (steps : List FoldStep) (wx : Nat) (pos : 0 < wx) (axis : FoldedAxes Bool steps)
    (a b : Nat) (p : Nat × List Nat) :
    yCapCoordinate steps (a,p) axis =
      (if yFoldLimit steps wx 0 axis = 0 then a else yCapCoordinate steps (b,p) axis) := by
  induction steps generalizing p with
  | nil => cases axis <;> simp [yCapCoordinate,baseCoordinate,foldedCoordinate,yFoldLimit,foldedLimit,planarLimit,
      Nat.ne_of_gt pos]
  | cons step rest ih =>
    change Option (FoldedAxes Bool rest) at axis
    cases axis with
    | none => rfl
    | some axis => exact ih axis (p.1,p.2.tail)

private theorem yLimit_rule (steps : List FoldStep) (wx : Nat) (pos : 0 < wx) (axis : FoldedAxes Bool steps) (hy : Nat) :
    yFoldLimit steps wx hy axis = (if yFoldLimit steps wx 0 axis = 0 then hy else yFoldLimit steps wx 0 axis) := by
  induction steps with
  | nil => cases axis <;> simp [yFoldLimit,foldedLimit,planarLimit,Nat.ne_of_gt pos]
  | cons step rest ih =>
    change Option (FoldedAxes Bool rest) at axis
    cases axis with
    | none => rfl
    | some axis => exact ih axis

theorem foldedPathSign_faces (x : EndOfLine.Instance) (first : Nat) (steps : List FoldStep)
    (chain : FoldChain first (refinementSide x) steps) (positive : 0 < first)
    (p : AxisPoint (Nat × List Nat)) (axis : FoldedAxes (FoldedAxes Bool steps) steps) :
    let coord := foldedCoordinate (yCapCoordinate steps) steps p axis
    (coord = 0 → foldedPathSign x steps p axis = true) ∧
      (coord = foldedLimit (yFoldLimit steps first) steps first axis → foldedPathSign x steps p axis = false) := by
  have side : 0 < refinementSide x := by unfold refinementSide planarSide; positivity
  have old (p : AxisPoint Nat) (axis : Bool) :
      (baseCoordinate (p.1,p.2.2) axis = 0 → refinedPathSign (x,planeOfAxis p,axis) = true) ∧
      (baseCoordinate (p.1,p.2.2) axis = planarLimit (refinementSide x) (refinementSide x) axis →
        refinedPathSign (x,planeOfAxis p,axis) = false) := by
    cases axis <;> simp [baseCoordinate,planarLimit,planeOfAxis,refinedPathSign] <;> omega
  have xFaces (q : AxisPoint (Nat × List Nat)) (a : FoldedAxes Bool steps) :
      (yCapCoordinate steps (q.1,q.2.2) a = 0 → xFoldSign x steps (swapCoordinates q) a = true) ∧
      (yCapCoordinate steps (q.1,q.2.2) a = yFoldLimit steps first (refinementSide x) a →
        xFoldSign x steps (swapCoordinates q) a = false) :=
    foldedAxisLabel_faces baseCoordinate (planarLimit (refinementSide x))
      (fun p axis => refinedPathSign (x,planeOfAxis p,axis)) first _ steps chain
      (by intro a u v other; cases a <;> simp [planarLimit,baseCoordinate,Nat.ne_of_gt side])
      (by intro a w; cases a <;> simp [planarLimit,Nat.ne_of_gt side]) old (swapCoordinates q) a
  exact foldedAxisLabel_faces (yCapCoordinate steps) (yFoldLimit steps first)
    (fun q => xFoldSign x steps (swapCoordinates q)) first _ steps chain
    (yCap_rule steps first positive) (yLimit_rule steps first positive) xFaces p axis

theorem xCap_order (v : Nat) (steps : List FoldStep) (p : GridPoint) (aux : List Nat)
    (len : aux.length = steps.length) :
    (axisOrder planarAxes steps).map (inwardCap baseCoordinate steps (p,aux,v)) =
      aux.map (fun c => c == 0) ++ [p.x == 0,v == 0] := by
  have maps : (axisOrder planarAxes steps).map (inwardCap baseCoordinate steps (p,aux,v)) =
      ((axisOrder planarAxes steps).map (foldedCoordinate baseCoordinate steps (p.x,aux,v))).map (· == 0) := by
    rw [List.map_map]
    rfl
  rw [maps, axisOrder_coordinates _ _ _ _ len, List.map_append]
  rfl

theorem yCap_order (steps rest : List FoldStep) (x : Nat) (xAux : List Nat)
    (xLen : xAux.length = steps.length) (p : GridPoint) (aux : List Nat) (len : aux.length = rest.length) :
    (axisOrder (axisOrder planarAxes steps) rest).map (inwardCap (yCapCoordinate steps) rest (p,aux,x,xAux)) =
      aux.map (fun c => c == 0) ++ xAux.map (fun c => c == 0) ++ [x == 0,p.x == 0] := by
  have maps : (axisOrder (axisOrder planarAxes steps) rest).map
      (inwardCap (yCapCoordinate steps) rest (p,aux,x,xAux)) =
      ((axisOrder (axisOrder planarAxes steps) rest).map
        (foldedCoordinate (yCapCoordinate steps) rest (p.x,aux,x,xAux))).map (· == 0) := by
    rw [List.map_map]
    rfl
  rw [maps, axisOrder_coordinates _ _ _ _ len]
  change List.map (· == 0) (aux ++ (axisOrder planarAxes steps).map (foldedCoordinate baseCoordinate steps (x,xAux,p.x))) = _
  rw [axisOrder_coordinates _ _ _ _ xLen, List.map_append, List.map_append, List.append_assoc]
  rfl

/-- Label evaluation gives the sign vector for folding the first, then the
second, of the original grid axes. -/
theorem label_replay (x : EndOfLine.Instance) (steps : List FoldStep)
    (px py : Nat) (xAux yAux : List Nat) (xLen : xAux.length = steps.length) (yLen : yAux.length = steps.length) :
    let (u,_,traceX) := recordAxis (px,xAux,steps)
    let (v,_,traceY) := recordAxis (py,yAux,steps)
    let initial := [refinedPathSign (x,⟨u,v⟩,false),refinedPathSign (x,⟨u,v⟩,true)]
    let signsX := traceX.foldl (fun bits f => labelXFrame (v,bits,f)) initial
    traceY.foldl (fun bits f => labelYFrame (px,xAux,bits,f)) signsX =
      (axisOrder (axisOrder planarAxes steps) steps).map (foldedPathSign x steps (py,yAux,px,xAux)) := by
  let v := (recordAxis (py,yAux,steps)).1
  have first := axisOrder_replay planarAxes (fun p axis => refinedPathSign (x,⟨p.1,p.2.2⟩,axis))
    (inwardCap baseCoordinate) (fun c a => a.map (· == 0) ++ [c == 0,v == 0]) v (xCap_order v) steps px xAux xLen
  change (recordAxis (px,xAux,steps)).2.2.foldl (fun bits f => labelXFrame (v,bits,f))
      [refinedPathSign (x,⟨(recordAxis (px,xAux,steps)).1,v⟩,false),
        refinedPathSign (x,⟨(recordAxis (px,xAux,steps)).1,v⟩,true)] =
      (axisOrder planarAxes steps).map (xFoldSign x steps (px,xAux,v)) at first
  dsimp only
  rw [first]
  exact axisOrder_replay (axisOrder planarAxes steps) (fun p => xFoldSign x steps (p.2.2.1,p.2.2.2,p.1))
    (inwardCap (yCapCoordinate steps)) (fun c a => a.map (· == 0) ++ xAux.map (· == 0) ++ [px == 0,c == 0])
    (px,xAux) (fun rest p a len => yCap_order steps rest px xAux xLen p a len) steps py yAux yLen

def projectFolds (steps : List FoldStep) (p : AxisPoint (Nat × List Nat)) : GridPoint :=
  planeOfAxis (decodeAxis steps (swapCoordinates (decodeAxis steps p)))

/-- A sign-covering set on the final unary grid remains sign-covering in
one small square of the unfurled planar grid. -/
theorem foldedPathSign_recovers (x : EndOfLine.Instance) (last first : Nat) (steps : List FoldStep)
    (chain : FoldChain first last steps) (points : List (AxisPoint (Nat × List Nat)))
    (yBounds : ∀ p ∈ points, foldBounds first steps.length p)
    (xBounds : ∀ p ∈ points, foldBounds first steps.length (swapCoordinates p))
    (yNear : ∀ p ∈ points, ∀ q ∈ points, foldNear p q)
    (xNear : ∀ p ∈ points, ∀ q ∈ points, foldNear (swapCoordinates p) (swapCoordinates q))
    (covers : signCovering (foldedPathSign x steps) points) :
    let planar := points.map (projectFolds steps)
    signCovering (fun p axis => refinedPathSign (x,p,axis)) planar ∧
      (∀ p ∈ planar, p.x ≤ last ∧ p.y ≤ last) ∧
      ∀ p ∈ planar, ∀ q ∈ planar, closeGridPoints p q := by
  let afterY := points.map (decodeAxis steps)
  let afterSwap := afterY.map swapCoordinates
  obtain ⟨ySigns,yBounded,yClose⟩ := foldSchedule_recovers
    (fun p => xFoldSign x steps (swapCoordinates p)) (inwardCap (yCapCoordinate steps))
    first last steps chain points yBounds yNear covers
  have planarXBounds (p : AxisPoint Nat) (hp : p ∈ afterSwap) : foldBounds first steps.length p := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have fixed := decodeAxis_payload steps b
    simpa only [foldBounds,swapCoordinates,fixed] using xBounds b hb
  have planarXNear (p : AxisPoint Nat) (hp : p ∈ afterSwap) (q : AxisPoint Nat) (hq : q ∈ afterSwap) :
      foldNear p q := by
    obtain ⟨p',hp',rfl⟩ := List.mem_map.mp hp
    obtain ⟨q',hq',rfl⟩ := List.mem_map.mp hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp'
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq'
    have fixedA := decodeAxis_payload steps a
    have fixedB := decodeAxis_payload steps b
    simpa only [foldNear,swapCoordinates,fixedA,fixedB] using xNear a ha b hb
  have planarXSigns : signCovering (xFoldSign x steps) afterSwap := by
    intro axis
    obtain ⟨⟨p,hp,yes⟩,⟨q,hq,no⟩⟩ := ySigns axis
    exact ⟨⟨swapCoordinates p,List.mem_map_of_mem hp,yes⟩,⟨swapCoordinates q,List.mem_map_of_mem hq,no⟩⟩
  obtain ⟨xSigns,xBounded,xClose⟩ := foldSchedule_recovers
    (fun p axis => refinedPathSign (x,planeOfAxis p,axis)) (inwardCap baseCoordinate)
    first last steps chain afterSwap planarXBounds planarXNear planarXSigns
  let afterX := afterSwap.map (decodeAxis steps)
  have image : afterX.map planeOfAxis = points.map (projectFolds steps) := by
    simp only [afterX,afterSwap,afterY,List.map_map]
    rfl
  have yOf (p : AxisPoint Nat) (hp : p ∈ afterX) : ∃ q ∈ afterY, p.2.2 = q.1 := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨b,hb,decodeAxis_payload steps (swapCoordinates b)⟩
  dsimp only
  rw [← image]
  constructor
  · intro axis
    obtain ⟨⟨p,hp,yes⟩,⟨q,hq,no⟩⟩ := xSigns axis
    exact ⟨⟨planeOfAxis p,List.mem_map_of_mem hp,yes⟩,⟨planeOfAxis q,List.mem_map_of_mem hq,no⟩⟩
  constructor
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,e⟩ := yOf a ha
    exact ⟨(xBounded a ha).1,by simpa only [planeOfAxis,e] using (yBounded b hb).1⟩
  · intro p hp q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    obtain ⟨u,hu,eu⟩ := yOf a ha
    obtain ⟨v,hv,ev⟩ := yOf b hb
    exact ⟨(xClose a ha b hb).1,(xClose b hb a ha).1,
      by simpa only [planeOfAxis,eu,ev] using (yClose u hu v hv).1,
      by simpa only [planeOfAxis,eu,ev] using (yClose v hv u hu).1⟩

end TFNP.PlanarPath
