import TFNP.Data.Circuit.BooleanBounds
import TFNP.Problems.Tucker.SignCluster

/-! # Select a sign-covering cluster from cached circuit evaluations -/

namespace TFNP.Tucker

abbrev ClusterInput := Instance × List Bits
abbrev LabeledPoint := Bits × Bits
abbrev ClusterLabels := List Nat × LabeledPoint × List LabeledPoint

def labelPoint (circuit : BooleanCircuit) (point : Bits) : LabeledPoint :=
  (point, BooleanCircuit.evaluate (circuit, point))

theorem labelPoint_widths (circuit : BooleanCircuit) (point : Bits) :
    (labelPoint circuit point).1.length = point.length ∧
      (labelPoint circuit point).2.length = circuit.outputs.length :=
  ⟨rfl, BooleanCircuit.eval_length ..⟩

ptime_source_postcondition labelPoint using labelPoint_widths

def labelClusterPoints (input : ClusterInput) : ClusterLabels :=
  let (x, points) := input
  (x.bounds, labelPoint x.labeling [], points.map (labelPoint x.labeling))

private def labeledSign (p : LabeledPoint) (axis : Nat) : Bool := p.2[axis]?.getD false

def labeledCandidates (input : ClusterLabels) : List LabeledPoint :=
  let (bounds, fallback, points) := input
  let anchor := points.headD fallback
  anchor :: (List.range bounds.length).map fun i =>
    (points.find? fun p => labeledSign p i != labeledSign anchor i).getD anchor

theorem labeledCandidates_length (input : ClusterLabels) : (labeledCandidates input).length = input.1.length + 1 := by
  rcases input with ⟨bounds, fallback, points⟩
  simp [labeledCandidates]

ptime_source_postcondition labeledCandidates using labeledCandidates_length

def coversLabeledSigns (bounds : List Nat) (points : List LabeledPoint) : Bool :=
  (List.range bounds.length).all fun i => (points.any fun p => labeledSign p i) && (points.any fun p => !(labeledSign p i))

def selectLabeledCluster (input : ClusterLabels) : List Bits :=
  let candidate := labeledCandidates input
  let erase := (List.range candidate.length).find? fun i => coversLabeledSigns input.1 (candidate.eraseIdx i)
  (candidate.eraseIdx (erase.getD 0)).map Prod.fst

private theorem labeledCandidates_eq (x : Instance) (points : List Bits) :
    labeledCandidates (labelClusterPoints (x, points)) =
      (clusterCandidates x points).map (fun p => (p, x.labeling.eval p)) := by
  let label := fun p => (p, x.labeling.eval p)
  have anchor : (points.map label).headD (label []) = label (points.headD []) := by
    cases points <;> rfl
  have pointLabel : labelPoint x.labeling = label := rfl
  simp only [labeledCandidates, labelClusterPoints, clusterCandidates, List.map_cons, List.map_map, pointLabel]
  rw [show (points.map (fun p => (p, x.labeling.eval p))).headD ([], x.labeling.eval []) = _ from anchor]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.find?_map]
  change ((points.find? fun p => signAt x p i != signAt x (points.headD []) i).map label).getD
    (label (points.headD [])) = label ((points.find? fun p => signAt x p i != signAt x (points.headD []) i).getD (points.headD []))
  cases points.find? (fun p => signAt x p i != signAt x (points.headD []) i) <;> rfl

private theorem coversLabeledSigns_eq (x : Instance) (points : List Bits) :
    coversLabeledSigns x.bounds (points.map fun p => (p, x.labeling.eval p)) = coversSigns x points := by
  simp [coversLabeledSigns, coversSigns, labeledSign, List.any_map, Function.comp_def]

theorem selectLabeledCluster_eq (input : ClusterInput) :
    selectLabeledCluster (labelClusterPoints input) = selectCluster input.1 input.2 := by
  rcases input with ⟨x, points⟩
  unfold selectLabeledCluster selectCluster
  rw [labeledCandidates_eq]
  change (let candidate := (clusterCandidates x points).map (fun p => (p, x.labeling.eval p))
    let erase := (List.range candidate.length).find? fun i => coversLabeledSigns x.bounds (candidate.eraseIdx i)
    (candidate.eraseIdx (erase.getD 0)).map Prod.fst) = _
  simp only [List.length_map, List.eraseIdx_map, coversLabeledSigns_eq, List.map_map]
  change List.map id _ = _
  exact List.map_id _

end TFNP.Tucker
