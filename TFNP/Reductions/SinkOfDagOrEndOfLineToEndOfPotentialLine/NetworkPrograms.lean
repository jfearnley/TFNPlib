import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.LineMatching
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.IndexedDag

/-! # Natural-coordinate queries for the ranked network -/

namespace TFNP.PathCompression

open PlanarPath PTime.Encoding

structure NetworkData where
  dag : SinkOfDag.Instance
  line : EndOfLine.Instance
  deriving BinaryEncoding

structure Cursor where
  tag : Nat
  copy : Nat
  owner : Nat
  row : Nat
  column : Nat
  deriving DecidableEq, Repr, BinaryEncoding

abbrev NetworkCoordinates := Nat × Nat × Nat

def networkDimensions (d : NetworkData) : NetworkCoordinates :=
  let count := dagVertexCount d.dag
  let holes := lineHoles d.line
  (holes,count,dagLength holes count)

def cursorCoordinates (p : Cursor) : List Nat := [p.tag,p.copy,p.owner,p.row,p.column]
def uninitializedCursor : Cursor := ⟨0,0,0,0,0⟩
def cursorFromCoordinates (slots : List Nat) : Cursor :=
  ⟨slots[0]?.getD 0,slots[1]?.getD 0,slots[2]?.getD 0,slots[3]?.getD 0,slots[4]?.getD 0⟩

def cursorValid (input : NetworkCoordinates × Cursor) : Bool :=
  let ((holes,size,length),p) := input
  p == uninitializedCursor || ((p.tag == 1 || p.tag == 2) && p.copy < holes && p.owner < size &&
    p.column ≤ length && p.row < holes+(length-p.column))

def matchNextNat (input : EndOfLine.Instance × Nat) : Option Nat :=
  let (line,i) := input
  let j := vertexNext line i
  if 0 < j && j < vertexCount line && vertexPrev line j == i then some (j-1) else none

def matchPrevNat (input : EndOfLine.Instance × Nat) : Option Nat :=
  let (line,h) := input
  let j := h+1
  let i := vertexPrev line j
  if i < vertexCount line && vertexNext line i == j then some i else none

theorem matchNextNat_eq (x : EndOfLine.Instance) (i : Fin (lineHoles x+1)) :
    matchNextNat (x,i.val) = (lineNext x i).map Fin.val := by
  unfold matchNextNat lineNext
  dsimp only
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]
  split <;> rfl

theorem matchPrevNat_eq (x : EndOfLine.Instance) (i : Fin (lineHoles x)) :
    matchPrevNat (x,i.val) = (linePrev x i).map Fin.val := by
  unfold matchPrevNat linePrev
  dsimp only
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  split <;> rfl

def dagNextNat (input : SinkOfDag.Instance × Nat) : Option Nat :=
  let (dag,i) := input
  if dag.hasEdge (dagBitsAt dag i) then some (dagVertexNext dag i) else none

theorem dagNextNat_eq (x : SinkOfDag.Instance) (valid : x.valid = true) (i : Fin (dagVertexCount x)) :
    dagNextNat (x,i.val) = ((indexedDag x valid).next i).map Fin.val := by
  unfold dagNextNat indexedDag indexedDagNext
  dsimp only
  split <;> rfl

def compressionNext (input : NetworkData × Nat × Nat) : Option Nat :=
  let (data,extra,row) := input
  let holes := lineHoles data.line
  if row < holes+1 then matchNextNat (data.line,row)
  else if row < holes+extra+1 then some (row-1) else none

def compressionPrev (input : NetworkData × Nat × Nat) : Option Nat :=
  let (data,extra,row) := input
  let holes := lineHoles data.line
  if row < holes then matchPrevNat (data.line,row)
  else if row < holes+extra then some (row+1) else none

theorem compressionNext_eq (data : NetworkData) (extra row : Nat) :
    compressionNext (data,extra,row) = forward (fromLine data.line) extra row := by
  unfold compressionNext forward
  dsimp only
  by_cases inside : row < lineHoles data.line+1
  · simp only [ite_eq_left inside,dite_eq_left inside,fromLine]
    exact matchNextNat_eq data.line ⟨row,inside⟩
  · simp only [ite_eq_right inside,dite_eq_right inside]

theorem compressionPrev_eq (data : NetworkData) (extra row : Nat) :
    compressionPrev (data,extra,row) = backward (fromLine data.line) extra row := by
  unfold compressionPrev backward
  dsimp only
  by_cases inside : row < lineHoles data.line
  · simp only [ite_eq_left inside,dite_eq_left inside,fromLine]
    exact matchPrevNat_eq data.line ⟨row,inside⟩
  · simp only [ite_eq_right inside,dite_eq_right inside]

def dagNetworkNext (input : NetworkData × Cursor) : Option Cursor :=
  let (data,p) := input
  let (holes,_,length) := networkDimensions data
  match dagNextNat (data.dag,p.owner) with
  | none => none
  | some next =>
    if p.column == length && p.row < holes then
      some { p with owner := next, row := holes*p.owner+p.row, column := 0 }
    else if p.column < length then
      (compressionNext (data,length-p.column-1,p.row)).map fun row => { p with row := row, column := p.column+1 }
    else none

def dagNetworkPrev (input : NetworkData × Cursor) : Option Cursor :=
  let (data,p) := input
  let (holes,size,length) := networkDimensions data
  if p.column == 0 then
    let source := p.row/holes
    if source < size && dagNextNat (data.dag,source) == some p.owner && 0 < holes then
      some { p with owner := source, row := p.row%holes, column := length }
    else none
  else if ((dagNextNat (data.dag,p.owner)).isSome && p.column ≤ length) then
    (compressionPrev (data,length-p.column,p.row)).map fun row => { p with row := row, column := p.column-1 }
  else none

def seedCursor (tag copy : Nat) : Cursor := ⟨tag,copy,0,0,0⟩
def Cursor.isSeed (p : Cursor) : Bool := p.owner == 0 && p.row == 0 && p.column == 0

def mirroredNext (input : NetworkData × Cursor) : Option Cursor :=
  let (data,p) := input
  if p.tag == 0 then (matchNextNat (data.line,lineHoles data.line)).map (seedCursor 1)
  else if p.tag == 1 then dagNetworkNext (data,p)
  else
    match dagNetworkPrev (data,p) with
    | some previous => some previous
    | none =>
      if (dagNetworkNext (data,p)).isSome then
        if p.isSeed then (matchNextNat (data.line,p.copy)).map (seedCursor 1)
        else some { p with tag := 1 }
      else none

def mirroredPrev (input : NetworkData × Cursor) : Option Cursor :=
  let (data,p) := input
  if p.tag == 0 then none
  else if p.tag == 2 then dagNetworkNext (data,p)
  else
    match dagNetworkPrev (data,p) with
    | some previous => some previous
    | none =>
      if (dagNetworkNext (data,p)).isSome then
        if p.isSeed then (matchPrevNat (data.line,p.copy)).map fun index =>
          if index < lineHoles data.line then seedCursor 2 index else uninitializedCursor
        else some { p with tag := 2 }
      else none

end TFNP.PathCompression
