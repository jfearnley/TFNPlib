import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ThickGrid
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.MarginalProgram
import TFNP.Data.Polymatrix.GridRounding

/-! # Compute the source square from the input coordinates of a path solution -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal

open Caterpillar Polymatrix

def firstSampleCell (side : Nat) (prob : Rational) : Nat :=
  let scaled := prob.mulRaw ⟨Int.ofNat (10 * (side - 1)), 1⟩
  Polymatrix.GridRounding.floorTicks 1 (scaled.addRaw ⟨1, 20⟩)

def recover (input : DiscreteBrouwer2D.Instance × Profile) : DiscreteBrouwer2D.Answer :=
  let (g, profile) := input
  if g.valid then
    let side := 4 * ThickGrid.side g
    let x := firstSampleCell side (spineRaw (profile, 1, 1))
    let y := firstSampleCell side (spineRaw (profile, 1, 3))
    .square (ThickGrid.point g x y)
  else .invalidInstance

ptime_compile_compact recover

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal
