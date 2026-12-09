import TFNP.Reductions.EndOfLineToStrongSperner.FoldedSample
import TFNP.Reductions.EndOfLineToStrongSperner.RefinedPathProgram

/-! # Evaluate a folded planar label by decoding and replaying the caps -/

namespace TFNP.PlanarPath

open PTime.Encoding

structure FoldLabelFrame where
  coordinate : Nat
  older : List Nat
  direction : Bool
  capped : Bool
  deriving BinaryEncoding

def recordFold (input : (Nat × List Nat × List FoldLabelFrame) × FoldStep) : Nat × List Nat × List FoldLabelFrame :=
  let ((position,aux,history),step) := input
  let p : GridPoint := ⟨position,aux.headD 0⟩
  let next := min step.originalLast (snakeDecode step.chunk p)
  let frame := ⟨position,aux.tail,snakeDirection step.chunk p,snakeCap step.chunk p⟩
  (next,aux.tail,frame :: history)

def recordAxis (input : Nat × List Nat × List FoldStep) : Nat × List Nat × List FoldLabelFrame :=
  let (axis,aux,steps) := input
  steps.foldl (fun state step => recordFold (state,step)) (axis,aux,[])

def labelXFrame (input : Nat × Bits × FoldLabelFrame) : Bits :=
  let (y,prior,frame) := input
  frame.direction :: (if frame.capped then
    (frame.older.map (fun c => c == 0)) ++ [frame.coordinate == 0,y == 0] else prior)

def labelYFrame (input : Nat × List Nat × Bits × FoldLabelFrame) : Bits :=
  let (x,xAux,prior,frame) := input
  frame.direction :: (if frame.capped then
    (frame.older.map (fun c => c == 0)) ++ (xAux.map (fun c => c == 0)) ++ [x == 0,frame.coordinate == 0] else prior)

def foldedPathLabel (input : EndOfLine.Instance × List Nat) : Bits :=
  let (x,point) := input
  let side := refinementSide x
  let (last,steps) := axisFoldSchedule side
  let (yAux,rest) := point.splitAt steps.length
  let (xAux,xy) := rest.splitAt steps.length
  let px := min last (xy[0]?.getD 0)
  let py := min last (xy[1]?.getD 0)
  let (u,_,traceX) := recordAxis (px,xAux,steps)
  let (v,_,traceY) := recordAxis (py,yAux,steps)
  let original := refinedSignPair (x,⟨u,v⟩)
  let encodedX := traceX.foldl (fun bits frame => labelXFrame (v,bits,frame)) original
  traceY.foldl (fun bits frame => labelYFrame (px,xAux,bits,frame)) encodedX

def restorePlanarPoint (input : EndOfLine.Instance × List Nat) : GridPoint :=
  let (x,point) := input
  let side := refinementSide x
  let (last,steps) := axisFoldSchedule side
  let (yAux,rest) := point.splitAt steps.length
  let (xAux,xy) := rest.splitAt steps.length
  ⟨(restoreAxis steps (min last (xy[0]?.getD 0),xAux)).1,
    (restoreAxis steps (min last (xy[1]?.getD 0),yAux)).1⟩

theorem recordAxis_point (axis : Nat) (aux : List Nat) (steps : List FoldStep) :
    ((recordAxis (axis,aux,steps)).1,(recordAxis (axis,aux,steps)).2.1) = restoreAxis steps (axis,aux) := by
  have run (state : Nat × List Nat × List FoldLabelFrame) (steps : List FoldStep) :
      let result := steps.foldl (fun buf next => recordFold (buf,next)) state
      (result.1,result.2.1) = restoreAxis steps (state.1,state.2.1) := by
    induction steps generalizing state with
    | nil => rfl
    | cons step rest ih =>
      change let result := rest.foldl (fun buf next => recordFold (buf,next)) (recordFold (state,step));
        (result.1,result.2.1) = restoreAxis rest (unfoldFold step (state.1,state.2.1))
      exact ih (recordFold (state,step))
  exact run (axis,aux,[]) steps

theorem recordAxis_frames (axis : Nat) (aux : List Nat) (steps : List FoldStep) :
    (recordAxis (axis,aux,steps)).2.2.length = steps.length := by
  have run (state : Nat × List Nat × List FoldLabelFrame) (steps : List FoldStep) :
      (steps.foldl (fun buf next => recordFold (buf,next)) state).2.2.length = state.2.2.length+steps.length := by
    induction steps generalizing state with
    | nil => simp
    | cons step rest ih =>
      rcases state with ⟨axis,aux,history⟩
      rw [List.foldl_cons,ih]
      simp only [recordFold,List.length_cons]
      omega
  simpa only [recordAxis,List.length_nil,Nat.zero_add] using run (axis,aux,[]) steps

/-- Recording flight through a fold keeps earlier frames behind all frames
recorded on the remaining inner folds. -/
theorem recordAxis_append (axis : Nat) (aux : List Nat) (steps : List FoldStep)
    (history : List FoldLabelFrame) :
    (steps.foldl (fun state step => recordFold (state,step)) (axis,aux,history)).2.2 =
      (recordAxis (axis,aux,steps)).2.2 ++ history := by
  induction steps generalizing axis aux history with
  | nil => rfl
  | cons step rest ih =>
    let point : GridPoint := ⟨axis,aux.headD 0⟩
    let next := min step.originalLast (snakeDecode step.chunk point)
    let frame : FoldLabelFrame := ⟨axis,aux.tail,snakeDirection step.chunk point,snakeCap step.chunk point⟩
    change (rest.foldl (fun state step => recordFold (state,step)) (next,aux.tail,frame::history)).2.2 =
      (rest.foldl (fun state step => recordFold (state,step)) (next,aux.tail,[frame])).2.2 ++ history
    rw [ih next aux.tail (frame::history), ih next aux.tail [frame], List.append_assoc]
    rfl

theorem recordAxis_step (axis : Nat) (aux : List Nat) (step : FoldStep) (steps : List FoldStep) :
    (recordAxis (axis,aux,step::steps)).2.2 =
      (recordAxis ((unfoldFold step (axis,aux)).1,(unfoldFold step (axis,aux)).2,steps)).2.2 ++
        [⟨axis,aux.tail,snakeDirection step.chunk ⟨axis,aux.headD 0⟩,
          snakeCap step.chunk ⟨axis,aux.headD 0⟩⟩] := by
  let point : GridPoint := ⟨axis,aux.headD 0⟩
  let next := min step.originalLast (snakeDecode step.chunk point)
  let frame : FoldLabelFrame := ⟨axis,aux.tail,snakeDirection step.chunk point,snakeCap step.chunk point⟩
  exact recordAxis_append next aux.tail steps [frame]

end TFNP.PlanarPath
