import TFNP.Problems.Tucker.ClusterCertificate
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.AxisPlanCertificate
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.RecoveryPointCapacity
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldRecovery

/-! # Reuse the same fold schedule to decode every point in an answer -/

namespace TFNP.StrongTuckerFolding

open PTime.Encoding PTime.TM

abbrev FoldedRecoveryInput := Tucker.Instance × Tucker.Answer

def decodeFoldedAnswer (input : FoldedRecoveryInput) : Tucker.Answer :=
  let (x, answer) := input
  if x.valid .strongSquare then
    match answer with
    | .boundaryViolation p q => .boundaryViolation (decodePoint x p) (decodePoint x q)
    | .signCluster points => .signCluster (points.map (decodePoint x))
    | .invalidInstance | .complementary _ _ => .invalidInstance
  else .invalidInstance

def recoveryInstance (input : FoldedRecoveryInput) : Tucker.Instance := input.1

private def recoveryTicks (input : FoldedRecoveryInput) : List Unit := GridCoordinates.slotTicks input.1.bounds

private def recoveryPoints (input : FoldedRecoveryInput) : List Bits :=
  match input.2 with
  | .boundaryViolation p q => [p, q]
  | .signCluster points => points
  | .complementary _ _ | .invalidInstance => []

private def restoreAnswerShape (input : FoldedRecoveryInput × List Bits) : Tucker.Answer :=
  let ((x, answer), points) := input
  if x.valid .strongSquare then
    match answer with
    | .boundaryViolation _ _ => .boundaryViolation (points.headD []) (points[1]?.getD [])
    | .signCluster _ => .signCluster points
    | .complementary _ _ | .invalidInstance => .invalidInstance
  else .invalidInstance

private theorem restoreAnswerShape_eq (input : FoldedRecoveryInput) :
    restoreAnswerShape (input, decodePlannedPoints (squarePlan (recoveryInstance input), recoveryTicks input, recoveryPoints input)) =
      decodeFoldedAnswer input := by
  rcases input with ⟨x, answer⟩
  by_cases good : x.valid .strongSquare = true <;> cases answer <;>
    simp [restoreAnswerShape, decodePlannedPoints_eq, recoveryInstance, recoveryTicks, recoveryPoints, decodeFoldedAnswer, decodePoint, good]

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding foldedRecoveryEncoding : FoldedRecoveryInput
ptime_encoding plannedRecoveryPointsEncoding : PlannedRecoveryPoints
ptime_encoding recoveryTicksPointsEncoding : List Unit × List Bits
ptime_encoding recoveryShapeInputEncoding : FoldedRecoveryInput × List Bits
ptime_compile recoveryInstance
ptime_compile recoveryTicks
ptime_compile recoveryPoints
ptime_compile scanPlannedPoints as scanPlannedRecoveryPoints
ptime_compile reverseDecodedPoints as reverseRecoveredTuckerPoints
ptime_compile restoreAnswerShape

private noncomputable def decodePlannedPoints_tm_certificate :
    @Certificate PlannedRecoveryPoints (fun _ => List Bits) plannedRecoveryPointsEncoding
      (fun _ => Tucker.clusterPointsEncoding) decodePlannedPoints :=
  reverseRecoveredTuckerPoints_tm_certificate.comp scanPlannedRecoveryPoints_tm_certificate

noncomputable def decodeFoldedAnswer_tm_certificate :
    @Certificate FoldedRecoveryInput (fun _ => Tucker.Answer) foldedRecoveryEncoding
      (fun _ => Tucker.Answer.binaryEncoding) decodeFoldedAnswer := by
  let fields : PairInput unitPortsEncoding Tucker.clusterPointsEncoding :=
    PairInput.ofCanonical recoveryTicksPointsEncoding (by
      intro ticks points
      change constructor 0 (unitPortsEncoding.encode ticks ++ (Tucker.clusterPointsEncoding.encode points ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let planned : PairInput SquarePlan.binaryEncoding recoveryTicksPointsEncoding :=
    PairInput.ofCanonical plannedRecoveryPointsEncoding (by
      intro plan points
      change constructor 0 (SquarePlan.binaryEncoding.encode plan ++ (recoveryTicksPointsEncoding.encode points ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let shape : PairInput foldedRecoveryEncoding Tucker.clusterPointsEncoding :=
    PairInput.ofCanonical recoveryShapeInputEncoding (by
      intro input points
      change constructor 0 (foldedRecoveryEncoding.encode input ++ (Tucker.clusterPointsEncoding.encode points ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let rows := (fields.adapt (Certificate.identity recoveryTicksPointsEncoding)).comp
    (PairCertificate.pair recoveryTicks_tm_certificate recoveryPoints_tm_certificate)
  let decode := (planned.adapt decodePlannedPoints_tm_certificate).comp
    (PairCertificate.pair (foldedTuckerPlan_tm_certificate.comp recoveryInstance_tm_certificate) rows)
  exact (funext restoreAnswerShape_eq) ▸ (shape.adapt restoreAnswerShape_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity foldedRecoveryEncoding) decode)

end TFNP.StrongTuckerFolding
