import TFNP.Reductions.UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.Recovery

/-! # Boolean circuit programs for the padded forward line -/

namespace TFNP.ForwardLinePadding

open PTime.Encoding
open UniqueForwardEOPL (Instance)

inductive CircuitKind where
  | step | potential | activity
  deriving Repr, DecidableEq, BinaryEncoding

abbrev Mode := Instance × CircuitKind

def circuitInputs (mode : Mode) : List Unit := vertexAxes mode.1

def circuitOutputs (mode : Mode) : List Unit :=
  match mode.2 with
  | .step => vertexAxes mode.1
  | .potential => potentialAxes mode.1
  | .activity => [()]

def circuitProgram (input : Mode × Bits) : Bits :=
  let ((x, kind), bits) := input
  match kind with
  | .step => wireNext x bits
  | .potential => wireValue x bits
  | .activity => [wireActive x bits]

theorem circuitProgram_length (mode : Mode) (bits : Bits) (width : bits.length = (circuitInputs mode).length) :
    (circuitProgram (mode, bits)).length = (circuitOutputs mode).length := by
  obtain ⟨x, kind⟩ := mode
  cases kind with
  | step => exact wireNext_length x bits width
  | potential => exact wireValue_length x bits
  | activity => rfl

def stepMode (x : Instance) : Mode := (x, .step)
def valueMode (x : Instance) : Mode := (x, .potential)
def activityMode (x : Instance) : Mode := (x, .activity)

abbrev CircuitTriple := BooleanCircuit × BooleanCircuit × BooleanCircuit

def attach (circuits : CircuitTriple) : PaddedUniqueForwardEOPL.Instance :=
  ⟨circuits.1, circuits.2.1, circuits.2.2⟩

end TFNP.ForwardLinePadding
