import TFNP.Reductions.EndOfLineToStrongSperner.FoldLabelOrder

/-! # Record only the information consumed at each fold

The forward scan saves the current auxiliary sign. The backward replay
rebuilds the suffix of signs as it visits the frames. Each frame has a
constant number of fields and contains no copy of a coordinate suffix.
-/

namespace TFNP.PlanarPath

open PTime.Encoding

structure FoldMark where
  coordinate : Nat
  auxiliaryAtZero : Bool
  direction : Bool
  capped : Bool
  deriving BinaryEncoding

structure FoldReading where
  point : GridPoint
  chunk : Nat
  deriving BinaryEncoding

def FoldReading.mark (reading : FoldReading) : FoldMark :=
  ⟨reading.point.x,reading.point.y == 0,snakeDirection reading.chunk reading.point,
    snakeCap reading.chunk reading.point⟩

def markFold (input : (Nat × List Nat × List FoldMark) × FoldStep) : Nat × List Nat × List FoldMark :=
  let ((axis,aux,marks),step) := input
  let point : GridPoint := ⟨axis,aux.headD 0⟩
  let decoded := min step.originalLast (snakeDecode step.chunk point)
  let mark := (FoldReading.mk point step.chunk).mark
  (decoded,aux.tail,mark::marks)

def markAxis (input : Nat × List Nat × List FoldStep) : Nat × List Nat × List FoldMark :=
  let (axis,aux,steps) := input
  steps.foldl (fun state step => markFold (state,step)) (axis,aux,[])

def replayMark (fill : Nat → Bits → Bits) (state : Bits × Bits) (mark : FoldMark) : Bits × Bits :=
  (mark.auxiliaryAtZero::state.1,mark.direction::(if mark.capped then fill mark.coordinate state.1 else state.2))

theorem markAxis_point (axis : Nat) (aux : List Nat) (steps : List FoldStep) :
    ((markAxis (axis,aux,steps)).1,(markAxis (axis,aux,steps)).2.1) = restoreAxis steps (axis,aux) := by
  have run (state : Nat × List Nat × List FoldMark) (steps : List FoldStep) :
      let result := steps.foldl (fun state step => markFold (state,step)) state
      (result.1,result.2.1) = restoreAxis steps (state.1,state.2.1) := by
    induction steps generalizing state with
    | nil => rfl
    | cons step rest ih => exact ih (markFold (state,step))
  exact run _ _

private theorem markAxis_suffix (axis : Nat) (aux : List Nat) (steps : List FoldStep) (history : List FoldMark) :
    (steps.foldl (fun state step => markFold (state,step)) (axis,aux,history)).2.2 =
      (markAxis (axis,aux,steps)).2.2 ++ history := by
  induction steps generalizing axis aux history with
  | nil => rfl
  | cons step rest ih =>
    let p : GridPoint := ⟨axis,aux.headD 0⟩
    let next := min step.originalLast (snakeDecode step.chunk p)
    let mark : FoldMark := ⟨axis,p.y == 0,snakeDirection step.chunk p,snakeCap step.chunk p⟩
    change (rest.foldl (fun state s => markFold (state,s)) (next,aux.tail,mark::history)).2.2 =
      (rest.foldl (fun state s => markFold (state,s)) (next,aux.tail,[mark])).2.2 ++ history
    rw [ih next aux.tail (mark::history),ih next aux.tail [mark],List.append_assoc]
    rfl

private theorem markAxis_step (axis : Nat) (aux : List Nat) (step : FoldStep) (steps : List FoldStep) :
    let point : GridPoint := ⟨axis,aux.headD 0⟩
    let next := min step.originalLast (snakeDecode step.chunk point)
    (markAxis (axis,aux,step::steps)).2.2 = (markAxis (next,aux.tail,steps)).2.2 ++
      [⟨axis,point.y == 0,snakeDirection step.chunk point,snakeCap step.chunk point⟩] := by
  let point : GridPoint := ⟨axis,aux.headD 0⟩
  let next := min step.originalLast (snakeDecode step.chunk point)
  let mark : FoldMark := ⟨axis,point.y == 0,snakeDirection step.chunk point,snakeCap step.chunk point⟩
  exact markAxis_suffix next aux.tail steps [mark]

theorem axisOrder_replayMarks {Axis Other : Type} (base : List Axis) (old : AxisPoint Other → Axis → Bool)
    (cap : FoldCap Other Axis) (fill : Nat → Bits → Bits) (other : Other)
    (capOrder : ∀ (steps : List FoldStep) (p : GridPoint) (aux : List Nat), aux.length = steps.length →
      (axisOrder base steps).map (cap steps (p,aux,other)) = fill p.x (aux.map (· == 0)))
    (steps : List FoldStep) (axis : Nat) (aux : List Nat) (length : aux.length = steps.length) :
    let marked := markAxis (axis,aux,steps)
    let initial := base.map (old (marked.1,marked.2.1,other))
    marked.2.2.foldl (replayMark fill) ([],initial) =
      (aux.map (· == 0),(axisOrder base steps).map (foldedAxisLabel old cap steps (axis,aux,other))) := by
  induction steps generalizing axis aux with
  | nil =>
    have empty : aux = [] := List.length_eq_zero_iff.mp length
    subst aux
    rfl
  | cons step steps ih =>
    cases aux with
    | nil => contradiction
    | cons a rest =>
      let point : GridPoint := ⟨axis,a⟩
      let next := min step.originalLast (snakeDecode step.chunk point)
      have restLength : rest.length = steps.length := Nat.succ.inj length
      have histories := markAxis_step axis (a::rest) step steps
      change (markAxis (axis,a::rest,step::steps)).2.2 = (markAxis (next,rest,steps)).2.2 ++ _ at histories
      have outer := markAxis_point axis (a::rest) (step::steps)
      have inner := markAxis_point next rest steps
      change ((markAxis (axis,a::rest,step::steps)).1,(markAxis (axis,a::rest,step::steps)).2.1) =
        restoreAxis steps (next,rest) at outer
      have starts := congrArg (fun p : Nat × List Nat => (p.1,p.2,other)) (outer.trans inner.symm)
      change ((markAxis (axis,a::rest,step::steps)).1,(markAxis (axis,a::rest,step::steps)).2.1,other) =
        ((markAxis (next,rest,steps)).1,(markAxis (next,rest,steps)).2.1,other) at starts
      dsimp only
      rw [histories,List.foldl_append,starts]
      have replay := ih next rest restLength
      dsimp only at replay
      rw [replay,axisOrder_foldLabels]
      change ((a == 0)::rest.map (· == 0),snakeDirection step.chunk point ::
        (if snakeCap step.chunk point then fill axis (rest.map (· == 0)) else _)) =
        ((a == 0)::rest.map (· == 0),snakeDirection step.chunk point ::
          (if snakeCap step.chunk point then (axisOrder base steps).map (cap steps (point,rest,other)) else _))
      rw [capOrder steps point rest restLength]
      rfl

end TFNP.PlanarPath
