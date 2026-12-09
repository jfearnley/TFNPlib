import TFNP.Reductions.OPDCToUniqueForwardEOPL.WireDecodeCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierValidCertificate
import TFNP.Reductions.OPDCToUniqueForwardEOPL.RecoverySplit

/-! # Decode and validate a wire vertex before evaluating its transition -/

namespace TFNP.OPDC.SliceWalk

abbrev WireSelection := WireResult × Bool × SearchResult

def decodeWireInput (input : Mode × Bits) : WireResult :=
  let ((x, value), bits) := input
  if value then (x, .error (potentialWireBits (x, bits))) else decodeSuccessorWire (x, bits)

def wireFrontier (input : WireResult) : FrontierInput :=
  (input.1, match input.2 with | .ok (.atFrontier f) => f | _ => [])

def wireFrontierValid (input : WireResult) : Bool :=
  let (x, f) := wireFrontier input
  frontierValid x x.bounds.length [] f

def finishWireSelection (input : WireSelection) : WireResult :=
  let ((x, vertex), valid, result) := input
  (x, match vertex with
    | .error bits => .error bits
    | .ok .source => .ok (.atFrontier (initial x))
    | .ok .sink => .ok .sink
    | .ok (.atFrontier f) =>
      if valid then
        match result with
        | .ok (.more next) => .ok (.atFrontier next)
        | .ok (.done _) | .error _ => .ok .sink
      else .ok (.atFrontier f))

theorem finishWireSelection_eq (input : Mode × Bits) :
    let decoded := decodeWireInput input
    finishWireSelection (decoded, wireFrontierValid decoded, evaluateFrontier (wireFrontier decoded)) = prepareWireProgram input := by
  rcases input with ⟨⟨x, value⟩, bits⟩
  cases value with
  | true => rfl
  | false =>
    by_cases good : (x.valid && wireVertex x bits) = true
    · simp only [decodeWireInput, decodeSuccessorWire, prepareWireProgram, Bool.false_eq_true, good, ↓reduceIte]
      cases decodeVertex x bits with
      | source | sink => rfl
      | atFrontier f =>
        simp only [finishWireSelection, wireFrontierValid, wireFrontier, evaluateFrontier, successor]
        by_cases active : frontierValid x x.bounds.length [] f = true
        · simp only [active, ↓reduceIte]
          cases result : topAdvance x f with
          | error => rfl
          | ok update => cases update <;> rfl
        · have inactive : frontierValid x x.bounds.length [] f = false := Bool.eq_false_iff.mpr active
          simp only [inactive, Bool.false_eq_true, ↓reduceIte]
    · simp only [decodeWireInput, decodeSuccessorWire, prepareWireProgram, Bool.false_eq_true, ite_eq_right good]
      rfl

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding modeEncoding : Mode
ptime_encoding wireProgramInputEncoding : Mode × Bits
ptime_encoding wireValidityResultEncoding : Bool × SearchResult
ptime_encoding wireSelectionEncoding : WireSelection
ptime_compile decodeWireInput as decodeOPDCWire
ptime_compile wireFrontier as readOPDCWireFrontier
ptime_compile wireFrontierValid as validateOPDCWireFrontier
ptime_compile finishWireSelection as chooseOPDCWireVertex

end TFNP.OPDC.SliceWalk
