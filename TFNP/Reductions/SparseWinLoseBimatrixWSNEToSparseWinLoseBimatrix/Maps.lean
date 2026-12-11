import TFNP.Data.Polymatrix.NashConversion.Certificate
import TFNP.Problems.BimatrixNash

/-! # Certified instance and recovery maps for the squared-tolerance reduction -/

namespace TFNP.SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix

open Polymatrix
open BimatrixNash (Data)

def buildData (x : Data) : Data :=
  { x with tolerance := ((x.tolerance.mulRaw x.tolerance).mulRaw ⟨1, 8⟩).normalize }

ptime_encoding recoveryEncoding : Data × Profile

def recoverData (input : Data × Profile) : Profile :=
  NashConversion.convertProfile input.1.tolerance input.1.game input.2

ptime_compile_compact [buildData, recoverData]

end TFNP.SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix
