import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.CoordinateCertificate

/-! # Decode a list of points with one shared schedule -/

namespace TFNP.StrongTuckerFolding

abbrev PlannedRecoveryPoints := SquarePlan × List Unit × List Bits

def appendDecodedPoint (plan : SquarePlan) (ticks : List Unit) (acc : List Bits) (point : Bits) : List Bits :=
  decodePlannedPoint plan ticks point :: acc

def scanPlannedPoints (input : PlannedRecoveryPoints) : List Bits :=
  input.2.2.foldl (appendDecodedPoint input.1 input.2.1) []

def reverseDecodedPoints (points : List Bits) : List Bits := points.reverse

def decodePlannedPoints (input : PlannedRecoveryPoints) : List Bits := reverseDecodedPoints (scanPlannedPoints input)

theorem decodePlannedPoints_eq (input : PlannedRecoveryPoints) :
    decodePlannedPoints input = input.2.2.map (decodePlannedPoint input.1 input.2.1) := by
  have eq (points acc : List Bits) :
      (points.foldl (appendDecodedPoint input.1 input.2.1) acc).reverse =
        acc.reverse ++ points.map (decodePlannedPoint input.1 input.2.1) := by
    induction points generalizing acc with
    | nil => simp
    | cons point rest ih =>
      simp only [List.foldl_cons, appendDecodedPoint, ih, List.reverse_cons, List.map_cons, List.append_assoc,
        List.singleton_append]
  exact eq input.2.2 []

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_source_fold_profile scanPlannedPoints for scanPlannedRecoveryPoints at appendDecodedPoint as recoveryPointFold

end TFNP.StrongTuckerFolding
