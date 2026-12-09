import TFNP.Reductions.EndOfLineToStrongSperner.FoldedCoordinates
import TFNP.Reductions.EndOfLineToStrongSperner.FoldReplay

/-! # Evaluate the padded labels using the compact scan and replay -/

namespace TFNP.PlanarPath

open PTime.Encoding

def compactFoldedPathLabel (input : EndOfLine.Instance × List Nat) : Bits :=
  let (x,coords) := input
  let (last,steps) := axisFoldSchedule (refinementSide x)
  let (py,yAux,px,xAux) := readFoldedPoint last steps.length coords
  let (u,_,xMarks) := markAxis (px,xAux,steps)
  let (v,_,yMarks) := markAxis (py,yAux,steps)
  let initial := refinedSignPair (x,⟨u,v⟩)
  let xSigns := replayFoldMarks ([],[v == 0],xMarks,initial)
  replayFoldMarks (xAux.map (· == 0) ++ [px == 0],[],yMarks,xSigns)

theorem compactLabel_replay (x : EndOfLine.Instance) (steps : List FoldStep)
    (px py : Nat) (xAux yAux : List Nat) (xLen : xAux.length = steps.length) (yLen : yAux.length = steps.length) :
    let u := (markAxis (px,xAux,steps)).1
    let v := (markAxis (py,yAux,steps)).1
    let initial := refinedSignPair (x,⟨u,v⟩)
    let xSigns := replayFoldMarks ([],[v == 0],(markAxis (px,xAux,steps)).2.2,initial)
    replayFoldMarks (xAux.map (· == 0) ++ [px == 0],[],(markAxis (py,yAux,steps)).2.2,xSigns) =
      (axisOrder (axisOrder planarAxes steps) steps).map (foldedPathSign x steps (py,yAux,px,xAux)) := by
  let u := (markAxis (px,xAux,steps)).1
  let v := (markAxis (py,yAux,steps)).1
  have first := axisOrder_replayMarks planarAxes
    (fun p axis => refinedPathSign (x,⟨p.1,p.2.2⟩,axis)) (inwardCap baseCoordinate)
    (fun c older => older ++ [] ++ [c == 0] ++ [v == 0]) v
    (by intro tail p aux len; simpa only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
      using xCap_order v tail p aux len)
    steps px xAux xLen
  have xEq : replayFoldMarks ([],[v == 0],(markAxis (px,xAux,steps)).2.2,refinedSignPair (x,⟨u,v⟩)) =
      (axisOrder planarAxes steps).map (xFoldSign x steps (px,xAux,v)) := by
    rw [refinedSignPair_eq]
    exact congrArg Prod.snd first
  dsimp only
  rw [xEq]
  have second := axisOrder_replayMarks (axisOrder planarAxes steps)
    (fun p => xFoldSign x steps (p.2.2.1,p.2.2.2,p.1)) (inwardCap (yCapCoordinate steps))
    (fun c older => older ++ (xAux.map (· == 0) ++ [px == 0]) ++ [c == 0] ++ []) (px,xAux)
    (by intro tail p aux len; simpa only [List.append_nil,List.append_assoc,List.cons_append,List.nil_append]
      using yCap_order steps tail px xAux xLen p aux len)
    steps py yAux yLen
  exact congrArg Prod.snd second

theorem compactFoldedPathLabel_eq (x : EndOfLine.Instance) (coords : List Nat)
    (length : let d := (axisFoldSchedule (refinementSide x)).2.length; d+d ≤ coords.length) :
    compactFoldedPathLabel (x,coords) = foldedPathLabel (x,coords) := by
  let schedule := axisFoldSchedule (refinementSide x)
  let d := schedule.2.length
  let point := readFoldedPoint schedule.1 d coords
  change d+d ≤ coords.length at length
  have xLen : point.2.2.2.length = schedule.2.length := by
    change ((coords.drop d).take d).length = d
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  have yLen : point.2.1.length = schedule.2.length := by
    change (coords.take d).length = d
    rw [List.length_take,Nat.min_eq_left (by omega)]
  rw [foldedPathLabel_read x coords length]
  exact compactLabel_replay x schedule.2 point.2.2.1 point.1 point.2.2.2 point.2.1 xLen yLen

end TFNP.PlanarPath
