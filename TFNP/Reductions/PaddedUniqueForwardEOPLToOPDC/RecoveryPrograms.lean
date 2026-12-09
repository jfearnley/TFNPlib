import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.ProjectedRecovery
import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.FoldCertificates

/-! # Prepare and finish the bisection recovery stages -/

namespace TFNP.PaddedLineBisection

open PTime PTime.Encoding PTime.TM
open PaddedUniqueForwardEOPL (Instance Answer)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev InspectionRest := Bits × List Bits
abbrev PreparedInspection := TargetInput × Bits
abbrev InspectionOutput := TargetInput × InspectionRest

def writeInspection (input : InspectionOutput) : InspectedPath :=
  ⟨input.2.1, input.1.1.follows, input.2.2.reverse⟩

ptime_encoding inspectionRestEncoding : InspectionRest
ptime_encoding preparedInspectionEncoding : PreparedInspection
ptime_encoding inspectionOutputEncoding : InspectionOutput
def readTargetLeaf (input : TargetSeed) : Bits := input.1

def readInspectionData (input : PreparedInspection) : TargetInput := input.1

def readInspectionLeaf (input : PreparedInspection) : Bits := input.2

ptime_compile writeInspection as writeBisectionInspection
ptime_compile readTargetLeaf
ptime_compile readInspectionData
ptime_compile readInspectionLeaf

inductive RecoveryMode where
  | invalid
  | fixedPoint
  | collision (axis : Option Nat)
  deriving BinaryEncoding

abbrev RecoveryInput := Instance × OPDC.Answer
abbrev RecoveryChoice := RecoveryMode × List Bits × List Bits
abbrev RecoveryWitnesses := InspectedPath × InspectedPath
abbrev RecoveryOutput := RecoveryChoice × RecoveryWitnesses

def leftBlocks (input : RecoveryInput) : List Bits :=
  match input.2 with
  | .fixedPoint p | .duplicate _ p _ | .opposing _ p _ => guesses input.1 p
  | .invalidInstance | .outward .. => []

def rightBlocks (input : RecoveryInput) : List Bits :=
  match input.2 with
  | .duplicate _ _ q | .opposing _ _ q => guesses input.1 q
  | .invalidInstance | .outward .. | .fixedPoint _ => []

def prepareLeft (input : RecoveryInput) : LeafInput := (input.1, whole input.1, leftBlocks input)

def prepareRight (input : RecoveryInput) : LeafInput := (input.1, whole input.1, rightBlocks input)

def prepareChoice (input : RecoveryInput) : RecoveryChoice :=
  let mode : RecoveryMode := if input.1.valid then
    match input.2 with
    | .fixedPoint _ => .fixedPoint
    | .duplicate .. => .collision none
    | .opposing slice _ _ => .collision (some (slice.length - 1))
    | .invalidInstance | .outward .. => .invalid
    else .invalid
  (mode, leftBlocks input, rightBlocks input)

def finishChoice : RecoveryOutput → Answer
  | ((.invalid, _, _), _, _) => .invalidInstance
  | ((.fixedPoint, _, _), a, _) => .lastOrBadStep a.leaf
  | ((.collision axis, lp, rp), a, b) => finishInspection axis lp rp a b

ptime_encoding recoveryEncoding : RecoveryInput
ptime_encoding recoveryChoiceEncoding : RecoveryChoice
ptime_encoding recoveryWitnessesEncoding : RecoveryWitnesses
ptime_encoding recoveryOutputEncoding : RecoveryOutput
ptime_compile_compact [
  prepareLeft as prepareLeftBisection,
  prepareRight as prepareRightBisection,
  prepareChoice as prepareBisectionChoice,
  finishChoice as finishBisectionChoice
]

end TFNP.PaddedLineBisection
