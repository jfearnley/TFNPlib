import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseSide

/-! # Compute the side length with a unary power schedule -/

namespace TFNP.MeteredSubdivision

open TFNP.LinearFixpoint PlanarPath

def staircaseBinarySide (x : EndOfPotentialLine.Instance) : Nat :=
  32*(meteredStride x*powerFor (2,x.potential.outputs.map (fun _ => ())))+16

theorem staircaseBinarySide_eq (x : EndOfPotentialLine.Instance) :
    staircaseBinarySide x = staircaseSide x := by
  simp only [staircaseBinarySide,staircaseSide,staircaseAddressLimit,powerFor_eq,List.length_map,BooleanCircuit.outputWidth]

ptime_compile staircaseBinarySide

end TFNP.MeteredSubdivision
