import TFNP.Reductions.OPDCToUniqueForwardEOPL.RecoverySplit

/-! # Route the decoded forward-line witnesses to the appropriate OPDC answer -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding

abbrev RecoveryVertices := Vertex × Vertex
abbrev DecodedRecoveryInput := RecoveryInput × RecoveryVertices

def firstRecoveryWire (input : RecoveryInput) : Instance × Bits :=
  (input.1, match input.2 with
    | .invalidInstance => []
    | .endOrBadStep v | .overlappingPotentials v _ => v)

def secondRecoveryWire (input : RecoveryInput) : Instance × Bits :=
  (input.1, match input.2 with | .overlappingPotentials _ w => w | _ => [])

def recoveryVertices (input : RecoveryInput) : RecoveryVertices :=
  let (x, v) := firstRecoveryWire input
  let (y, w) := secondRecoveryWire input
  (decodeVertex x v, decodeVertex y w)

def overrideWithVertices (input : DecodedRecoveryInput) : Option Answer :=
  let ((x, a), v, w) := input
  if x.valid then
    match a with
    | .invalidInstance => some .invalidInstance
    | .endOrBadStep bits => if bits.headD false then none else some .invalidInstance
    | .overlappingPotentials _ _ => some (recoverOverlap x v w)
  else some .invalidInstance

def queryWithVertex (input : DecodedRecoveryInput) : FrontierInput :=
  let ((x, a), v, _) := input
  (x, match a, v with | .endOrBadStep _, .atFrontier f => f | _, _ => [])

theorem overrideWithVertices_eq (input : RecoveryInput) :
    overrideWithVertices (input, recoveryVertices input) = recoveryOverride input := by
  rcases input with ⟨x, a⟩
  cases a <;> rfl

theorem queryWithVertex_eq (input : RecoveryInput) :
    queryWithVertex (input, recoveryVertices input) = recoveryQuery input := by
  rcases input with ⟨x, a⟩
  cases a with
  | invalidInstance | overlappingPotentials => rfl
  | endOrBadStep v =>
    simp only [queryWithVertex, recoveryVertices, firstRecoveryWire, secondRecoveryWire, recoveryQuery]
    cases decodeVertex x v <;> rfl

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding recoveryEncoding : RecoveryInput
ptime_encoding recoveryVertexEncoding : Vertex
ptime_encoding recoveryVerticesEncoding : RecoveryVertices
ptime_encoding decodedRecoveryInputEncoding : DecodedRecoveryInput
ptime_encoding recoveryOverrideEncoding : Option Answer
ptime_encoding recoveryChoiceEncoding : Option Answer × Answer
ptime_encoding recoveryFrontierInputEncoding : FrontierInput
ptime_compile firstRecoveryWire as readFirstOPDCRecoveryWire
ptime_compile secondRecoveryWire as readSecondOPDCRecoveryWire
ptime_compile overrideWithVertices as overrideOPDCRecoveryFromVertices
ptime_compile queryWithVertex as queryOPDCRecoveryFromVertex

ptime_compile_compact [
  recoverInstance as recoverOPDCInstance,
  chooseRecoveryAnswer as chooseOPDCAnswer
]

end TFNP.OPDC.SliceWalk
