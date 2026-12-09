import TFNP.Data.Circuit.MachineOffsets

/-! # Selecting the head movement from dynamic direction wires -/

namespace TFNP.MachineWindow

open BooleanCircuit

def headMoveCircuit (input : List Unit × List Unit × Nat × Nat × Nat) : BooleanCircuit :=
  let (ports,axes,start,left,right) := input
  let head := wireProjection (ports,wireBank axes start)
  let neg := head.plug (headMove (axes,true,false))
  let pos := head.plug (headMove (axes,false,true))
  let moveLeft := wireProjection (ports,[left])
  let moveRight := wireProjection (ports,[right])
  choose moveLeft neg (choose moveRight pos head)

private theorem headMove_inputWidth (axes : List Unit) (a b : Bool) :
    (headMove (axes,a,b)).inputWidth = axes.length := by
  simp [headMove, headRoutes, routingCircuit, routingZero, identityFor, emit, inputWidth]

private theorem headMove_outputWidth (axes : List Unit) (a b : Bool) :
    (headMove (axes,a,b)).outputWidth = axes.length := by
  simp [headMove,routingCircuit,outputWidth]

theorem headMoveCircuit_correct {n : Nat} (ports axes : List Unit) (start left right : Nat)
    (amount : axes.length = n+1) (headBound : start+axes.length ≤ ports.length)
    (leftReady : left < ports.length) (rightReady : right < ports.length)
    (v : Bits) (width : v.length = ports.length) (position : Fin (n+1)) (move : SignType)
    (readHead : (wireBank axes start).map (readWire v) = oneHot (n+1) position.val)
    (readLeft : readWire v left = decide ((move.cast : Int) < 0))
    (readRight : readWire v right = decide (0 < (move.cast : Int))) :
    (headMoveCircuit (ports,axes,start,left,right)).valid = true ∧
      (headMoveCircuit (ports,axes,start,left,right)).eval v =
        oneHot (n+1) (slideHead position move).val := by
  let head := wireProjection (ports,wireBank axes start)
  let neg := head.plug (headMove (axes,true,false))
  let pos := head.plug (headMove (axes,false,true))
  let lFlag := wireProjection (ports,[left])
  let rFlag := wireProjection (ports,[right])
  have headReady (pin : Nat) (there : pin ∈ wireBank axes start) : pin < ports.length := by
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp there
    exact (Nat.add_lt_add_left (List.mem_range.mp inside) _).trans_le headBound
  have hv := wireProjection_valid ports _ headReady
  have headBits : head.eval v = oneHot (n+1) position.val :=
    (wireProjection_eval ports _ v width).trans readHead
  have headWidth : head.outputWidth = axes.length := by
    simp [head,wireProjection,withOutputs,wireBank,outputWidth]
  have lValid := wireProjection_valid ports [left] (by intro pin hi; simpa using (List.mem_singleton.mp hi) ▸ leftReady)
  have rValid := wireProjection_valid ports [right] (by intro pin hi; simpa using (List.mem_singleton.mp hi) ▸ rightReady)
  have positiveStage :
      pos.valid = true ∧ pos.eval v = oneHot (n+1) (slideHead position SignType.pos).val := by
    obtain ⟨ok,result⟩ := headMove_correct axes amount position SignType.pos
    have connects := headWidth.trans (headMove_inputWidth axes false true).symm
    have validMove : (headMove (axes,false,true)).valid = true := ok
    refine ⟨valid_plug _ _ hv validMove connects,?_⟩
    change (head.plug (headMove (axes,false,true))).eval v = _
    rw [eval_plug head (headMove (axes,false,true)) v hv validMove connects,headBits]
    exact result
  have negativeStage :
      neg.valid = true ∧ neg.eval v = oneHot (n+1) (slideHead position SignType.neg).val := by
    obtain ⟨ok,result⟩ := headMove_correct axes amount position SignType.neg
    have connects := headWidth.trans (headMove_inputWidth axes true false).symm
    have validMove : (headMove (axes,true,false)).valid = true := ok
    refine ⟨valid_plug _ _ hv validMove connects,?_⟩
    change (head.plug (headMove (axes,true,false))).eval v = _
    rw [eval_plug head (headMove (axes,true,false)) v hv validMove connects,headBits]
    exact result
  have posWidth : pos.outputWidth = axes.length := by
    simpa only [← eval_length pos v, positiveStage.2, oneHot_length] using amount.symm
  have negWidth : neg.outputWidth = axes.length := by
    simpa only [← eval_length neg v, negativeStage.2, oneHot_length] using amount.symm
  have lBit : lFlag.eval v = [decide ((move.cast : Int) < 0)] := by
    rw [wireProjection_eval _ _ _ width,List.map_singleton,readLeft]
  have rBit : rFlag.eval v = [decide (0 < (move.cast : Int))] := by
    rw [wireProjection_eval _ _ _ width,List.map_singleton,readRight]
  have chooseRight := choose_correct rFlag pos head v (decide (0 < (move.cast : Int))) rValid
    positiveStage.1 hv rfl rfl width (posWidth.trans headWidth.symm) rBit
  have chooseLeft := choose_correct lFlag neg (choose rFlag pos head) v (decide ((move.cast : Int) < 0))
    lValid negativeStage.1 chooseRight.1 rfl chooseRight.2.1.symm width
    (negWidth.trans (chooseRight.2.2.1.trans posWidth).symm) lBit
  refine ⟨chooseLeft.1,?_⟩
  change (choose lFlag neg (choose rFlag pos head)).eval v = _
  rw [chooseLeft.2.2.2,chooseRight.2.2.2,negativeStage.2,positiveStage.2,headBits]
  have noMove : slideHead position 0 = position := by
    apply Fin.ext
    have fit := Nat.le_of_lt_succ position.isLt
    simp [slideHead,SignType.cast,fit]
  cases move <;> simp [SignType.cast,noMove]

ptime_compile headMoveCircuit

end TFNP.MachineWindow
