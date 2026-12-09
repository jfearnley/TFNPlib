import TFNP.Problems.Tucker.ClusterLabels

/-! # Polynomial-time cluster selection by labeling each sample once -/

namespace TFNP.Tucker

open PTime.Encoding PTime.TM

private def evaluateClusterLabels (input : ClusterInput) : List Bits :=
  ([] :: input.2).map input.1.labeling.eval

private def saveClusterLabels (input : ClusterInput × List Bits) : ClusterLabels :=
  match input.2 with
  | [] => (input.1.1.bounds, ([], []), [])
  | fallback :: labels => (input.1.1.bounds, ([], fallback), input.1.2.zip labels)

private theorem saveClusterLabels_eq (input : ClusterInput) :
    saveClusterLabels (input, evaluateClusterLabels input) = labelClusterPoints input := by
  rcases input with ⟨x, points⟩
  have zipped : points.zip (points.map x.labeling.eval) = points.map (labelPoint x.labeling) := by
    induction points with
    | nil => rfl
    | cons p points ih => simp only [List.map_cons, List.zip_cons_cons, ih]; rfl
  exact congrArg (fun labels => (x.bounds, labelPoint x.labeling [], labels)) zipped

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding clusterInputEncoding : ClusterInput
ptime_encoding clusterPointsEncoding : List Bits
ptime_encoding clusterLabelFrameEncoding : ClusterInput × List Bits
ptime_encoding clusterLabelsEncoding : ClusterLabels
ptime_compile evaluateClusterLabels as evaluateTuckerLabels
ptime_compile saveClusterLabels as attachTuckerLabels
ptime_compile selectLabeledCluster as selectCachedTuckerCluster

noncomputable def labelClusterPointsCertificate :
    @Certificate ClusterInput (fun _ => ClusterLabels) clusterInputEncoding
      (fun _ => clusterLabelsEncoding) labelClusterPoints := by
  let frame : PairInput clusterInputEncoding clusterPointsEncoding :=
    PairInput.ofCanonical clusterLabelFrameEncoding (by
      intro input labels
      change constructor 0 (clusterInputEncoding.encode input ++ (clusterPointsEncoding.encode labels ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  have saved := (frame.adapt attachTuckerLabels_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity clusterInputEncoding) evaluateTuckerLabels_tm_certificate)
  exact (funext saveClusterLabels_eq) ▸ saved

noncomputable def selectClusterCertificate :
    @Certificate ClusterInput (fun _ => List Bits) clusterInputEncoding
      (fun _ => clusterPointsEncoding) (fun input => selectCluster input.1 input.2) :=
  (funext selectLabeledCluster_eq) ▸ selectCachedTuckerCluster_tm_certificate.comp labelClusterPointsCertificate

end TFNP.Tucker
