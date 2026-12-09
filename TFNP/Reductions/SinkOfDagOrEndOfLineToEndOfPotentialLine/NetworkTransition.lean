import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkPrograms
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkWireFormat

/-! # Successor, predecessor, and potential programs on network wires -/

namespace TFNP.PathCompression

open Kuhn LinearFixpoint PTime.Encoding

abbrev NetworkProgramInput := NetworkData × Bool × Bool × Bits

def sourcePair (data : NetworkData) : Source := (data.dag,data.line)

def packCursor (input : NetworkData × Cursor) : Bits :=
  let (data,cursor) := input
  writeSlots (networkTicks (sourcePair data),cursorCoordinates cursor)

def unpackCursor (input : NetworkData × Bits) : Option Cursor :=
  let (data,wires) := input
  let cursor := cursorFromCoordinates (readSlots (networkTicks (sourcePair data),networkSlots,wires))
  if cursorValid (networkDimensions data,cursor) && packCursor (data,cursor) == wires then some cursor
  else none

def cursorPotential (input : NetworkData × Cursor) : Nat :=
  let (data,p) := input
  if p.tag == 0 then 0
  else
    let (_,_,stages) := networkDimensions data
    let limit := indexedDagCap data.dag*(stages+1)+stages
    let value := data.dag.value (dagBitsAt data.dag p.owner)*(stages+1)+p.column
    if p.tag == 2 then limit+1-value else limit+2+value

def networkTransitionProgram (input : NetworkProgramInput) : Bits :=
  let (data,potential,outgoing,wires) := input
  if potential then
    let rank := ((unpackCursor (data,wires)).map fun p => cursorPotential (data,p)).getD 0
    (writeSlot (networkWireAxes (sourcePair data),rank)).reverse
  else
    match unpackCursor (data,wires) with
    | none => wires
    | some p =>
      let neighbor := if outgoing then mirroredNext (data,p) else mirroredPrev (data,p)
      match neighbor with
      | none => wires
      | some q => packCursor (data,q)

end TFNP.PathCompression
