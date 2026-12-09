import TFNP.Reductions.OPDCToUniqueForwardEOPL.WireLine

/-! # Typed transition and output encoding for the OPDC circuits -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding

abbrev Mode := Instance × Bool

abbrev WireResult := Instance × Except Bits Vertex

def prepareWireProgram (input : Mode × Bits) : WireResult :=
  let ((x, value), bits) := input
  (x, if value then .error (wirePotential x bits)
    else if x.valid && wireVertex x bits then .ok (successor x (decodeVertex x bits)) else .error bits)

def finishWireProgram (input : WireResult) : Bits :=
  match input.2 with
  | .error bits => bits
  | .ok v => encodeVertex input.1 v

def wireProgram (input : Mode × Bits) : Bits := finishWireProgram (prepareWireProgram input)

def inputAxes (mode : Mode) : List Unit := vertexAxes mode.1

def outputAxes (mode : Mode) : List Unit := if mode.2 then potentialAxes mode.1 else vertexAxes mode.1

theorem wireProgram_potential (x : Instance) (bits : Bits) : wireProgram ((x, true), bits) = wirePotential x bits := rfl

theorem wireProgram_successor (x : Instance) (bits : Bits) (valid : x.valid = true) :
    wireProgram ((x, false), bits) = wireNext x bits := by
  by_cases canonical : wireVertex x bits = true <;>
    simp [wireProgram, prepareWireProgram, finishWireProgram, wireNext, valid, canonical]

theorem wireProgram_length (mode : Mode) (bits : Bits) (width : bits.length = (inputAxes mode).length) :
    (wireProgram (mode, bits)).length = (outputAxes mode).length := by
  rcases mode with ⟨x, value⟩
  cases value with
  | true => exact wirePotential_length x bits
  | false =>
    by_cases valid : x.valid = true
    · rw [wireProgram_successor x bits valid]
      exact wireNext_length valid width
    · simpa [wireProgram, prepareWireProgram, finishWireProgram, inputAxes, outputAxes, valid] using width

end TFNP.OPDC.SliceWalk
