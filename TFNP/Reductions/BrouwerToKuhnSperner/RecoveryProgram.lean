import TFNP.Problems.Brouwer
import TFNP.Problems.KuhnSperner
import TFNP.Data.Circuit.RationalTrace.WeightedBatch
import TFNP.Reductions.LinearFixpointToEndOfLine.ScaledGridColor

/-! # Recover an approximate Brouwer point or a Lipschitz violation -/

namespace TFNP.Brouwer

open Kuhn RationalCircuit LinearFixpoint ContinuousLocalOpt PTime PTime.Encoding PTime.TM

abbrev RecoveryInput := Instance × KuhnSperner.Answer

def vertexPoint (mesh : Nat) (k : GridKey) (i : Nat) : List Rational :=
  clippedGridSample (mesh, keyVertexWeights (k.origin,k.order,i))

def cellPoints (mesh : Nat) (k : GridKey) : List (List Rational) :=
  (List.range (k.origin.length+1)).map (vertexPoint mesh k)

structure RecoveryData where
  source : Instance
  points : List (List Rational)
  deriving BinaryEncoding

def prepareRecovery (input : RecoveryInput) : RecoveryData :=
  let (x, answer) := input
  let key := match answer with | .panchromatic key => key | .invalidInstance => ⟨[],[]⟩
  ⟨x,cellPoints x.mesh key⟩

def evaluationInput (data : RecoveryData) : WeightedBatchInput := (data.source.circuit,data.points)

def sampleRows (input : RecoveryData × List Rational) : List Sample :=
  let (data, trace) := input
  let width := data.source.circuit.gates.length
  data.points.zipIdx.map fun (p,i) => ⟨p, (trace.drop (i*width)).take width⟩

def violationCandidates (x : Instance) (samples : List Sample) : List (Sample × Nat) :=
  samples.flatMap fun sample => (List.range x.circuit.outputs.length).map (fun i => (sample,i))

def selectAnswer (x : Instance) (anchor : Sample) (samples : List Sample) : Answer :=
  match (violationCandidates x samples).find? (fun (other,i) => violatesLipschitz x anchor other i) with
  | none => .approximate anchor
  | some (other,i) => .lipschitzViolation anchor other i

def finishRecovery (input : RecoveryData × List Rational) : Answer :=
  if input.1.source.valid then
    let samples := sampleRows input
    selectAnswer input.1.source (samples.headD ⟨[],[]⟩) samples
  else .invalidInstance

def recover (input : RecoveryInput) : Answer :=
  let data := prepareRecovery input
  finishRecovery (data,evaluateWeightedBatch (evaluationInput data))

ptime_encoding recoveryInputEncoding : RecoveryInput
ptime_encoding recoveryFrameEncoding : RecoveryData × List Rational

ptime_compile_compact [vertexPoint, cellPoints, prepareRecovery, evaluationInput, finishRecovery]

noncomputable def recoverCertificate :
    @Certificate RecoveryInput (fun _ => Answer) recoveryInputEncoding (fun _ => Answer.binaryEncoding) recover := by
  let frame : PairInput RecoveryData.binaryEncoding linearTraceOutputEncoding :=
    PairInput.ofCanonical recoveryFrameEncoding (by
      intro data trace
      change constructor 0 (RecoveryData.binaryEncoding.encode data ++ (linearTraceOutputEncoding.encode trace ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let trace := evaluateWeightedBatchCertificate.comp evaluationInput_tm_certificate
  let finish := (frame.adapt finishRecovery_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity RecoveryData.binaryEncoding) trace)
  exact finish.comp prepareRecovery_tm_certificate

end TFNP.Brouwer
