import TFNP.Problems.RePolymatrix
import TFNP.Problems.RestrictedPolymatrixWSNE.Verifier

/-! # Certified support-and-budget check for RePolymatrix -/

namespace TFNP.RePolymatrix

open RestrictedPolymatrixWSNE (Request)

def checkRequest (r : Request) : Bool := checkCanonical r.tolerance r.data r.profile

ptime_compile_compact checkRequest as rePolymatrixRequest

end TFNP.RePolymatrix
