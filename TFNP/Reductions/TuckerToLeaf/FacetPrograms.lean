import TFNP.Reductions.TuckerToLeaf.SimplexLabels

/-! # PTime programs for the local label tests in Tucker’s parity graph -/

namespace TFNP.Tucker

def facetPortsProgram (input : Bool × List SignedLabel) : List Nat := signedFacetPorts input.1 input.2

ptime_compile facetPortsProgram
ptime_compile sortSignedVertices as sortSignedVertices
ptime_compile hasComplement as hasComplement

end TFNP.Tucker
