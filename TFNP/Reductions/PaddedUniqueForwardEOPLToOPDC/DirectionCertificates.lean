import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.FoldCertificates

/-! # Polynomial-time programs for the Boolean bisection grid -/

namespace TFNP.PaddedLineBisection

open PTime PTime.Encoding PTime.TM
open PaddedUniqueForwardEOPL (Instance)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev DirectionInput := Instance × Bits
abbrev DirectionOutput := DirectionInput × List Bits

def prepareLeaf (input : DirectionInput) : LeafInput :=
  let (x, bits) := input
  (x, whole x, guesses x bits)

def finishDirections (input : DirectionOutput) : Bits :=
  let ((x, bits), target) := input
  if x.valid then (bits.zip target.flatten).flatMap fun (a, b) => toward a b
  else bits.flatMap fun _ => [false, false]

ptime_encoding directionInputEncoding : DirectionInput
ptime_encoding directionOutputEncoding : DirectionOutput
ptime_compile prepareLeaf as bisectionPrepareLeaf
ptime_compile finishDirections as bisectionFinishDirections
ptime_compile inputAxes as bisectionInputs
ptime_compile outputAxes as bisectionOutputs

private theorem assembledDirection :
    (fun input => finishDirections (input, runTargets (prepareTargets (runLeaf (prepareLeaf input), prepareLeaf input)))) =
      foldDirectionBits := by
  funext input
  rcases input with ⟨x, bits⟩
  simp only [finishDirections, runTargets, prepareTargets, prepareLeaf, runLeaf, foldCachedTargets_eq, foldDirectionBits]

private noncomputable def directionCertificate :
    @Certificate DirectionInput (fun _ => Bits) directionInputEncoding (fun _ => vertexEncoding) foldDirectionBits := by
  let targetFrame : PairInput vertexEncoding leafInputEncoding :=
    PairInput.ofCanonical targetSeedEncoding (by
      intro bits data
      change constructor 0 (vertexEncoding.encode bits ++ (leafInputEncoding.encode data ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let outputFrame : PairInput directionInputEncoding targetListEncoding :=
    PairInput.ofCanonical directionOutputEncoding (by
      intro input targets
      change constructor 0 (directionInputEncoding.encode input ++ (targetListEncoding.encode targets ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let prepared := bisectionPrepareLeaf_tm_certificate
  let leaf := runLeaf_tm_certificate.comp prepared
  let targetProgram := runTargets_tm_certificate.comp bisectionPrepareTargets_tm_certificate
  let targets := (targetFrame.adapt targetProgram).comp (PairCertificate.pair leaf prepared)
  let output := (outputFrame.adapt bisectionFinishDirections_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity directionInputEncoding) targets)
  exact assembledDirection ▸ output

noncomputable def rawDirectionCertificate :
    @Certificate (Instance × Bits) (fun _ => Bits) directionInputEncoding (fun _ => Raw.encoding) foldDirectionBits :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp directionCertificate

end TFNP.PaddedLineBisection
