import TFNP.Reductions.TuckerToLeaf.StartDegree
import TFNP.Reductions.TuckerToLeaf.LeafAnswer

/-! # Connect the wire-level Leaf answers to complementary faces -/

namespace TFNP.Tucker

open PTime.Encoding

private theorem decodedFace_valid_of_candidate (x : Instance) (bits : Bits) (nonempty : graphCandidates (x, bits) ≠ []) :
    faceValid x.bounds (decodeFace (x, bits)) = true := by
  by_contra invalid
  have noIncident : incidentFaces (x, decodeFace (x, bits)) = [] := by simp [incidentFaces, invalid]
  exact nonempty (by simp [graphCandidates, noIncident])

theorem leafVertex_graphFacts (x : Instance) (bits : Bits) (solution : Leaf.IsSolution (buildLeaf x) (.vertex bits)) :
    bits ≠ encodeFace (x, startFace x.bounds) ∧
      (mutualGraphNeighbors (x, bits)).length = 1 ∧ faceValid x.bounds (decodeFace (x, bits)) = true := by
  simp only [Leaf.IsSolution, Leaf.check, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at solution
  obtain ⟨⟨⟨_, width⟩, nonzero⟩, neighbors⟩ := solution
  have standardWidth := (buildLeaf_selfMaps x).2.2.1
  have degree : (mutualGraphNeighbors (x, bits)).length = 1 := by
    rw [← buildLeaf_neighbors x bits (width.trans standardWidth)]
    exact neighbors
  have nonstart : bits ≠ encodeFace (x, startFace x.bounds) := by
    rw [← buildLeaf_zero]
    exact fun eq => by simp [eq] at nonzero
  exact ⟨nonstart, degree, decodedFace_valid_of_candidate x bits (candidates_nonempty_of_degree x bits degree)⟩

/-- The certified maps form a reduction once the other leaves are characterized. -/
noncomputable def toLeafOfParityGraph
    (leafComplement : ∀ (x : Instance) (bits : Bits), x.valid .grid = true →
      bits ≠ encodeFace (x, startFace x.bounds) → (mutualGraphNeighbors (x, bits)).length = 1 →
      (complementaryFacePair (x, decodeFace (x, bits))).isSome = true) : Reduction (problem .grid) Leaf.problem where
  map := buildLeaf
  recover := recoverLeafAnswer
  map_certified := ⟨buildLeafCertificate⟩
  recover_certified := ⟨recoverLeafCertificate⟩
  correct x answer solution := by
    by_cases valid : x.valid .grid = true
    · cases answer with
      | invalidInstance =>
        have validGraph := (buildLeaf_valid_iff x).mpr (startDegree valid)
        change Leaf.IsSolution (buildLeaf x) .invalidInstance at solution
        simp [Leaf.IsSolution, Leaf.check, validGraph] at solution
      | vertex bits =>
        have checked : Leaf.IsSolution (buildLeaf x) (.vertex bits) := solution
        obtain ⟨nonstart, degree, faceOK⟩ := leafVertex_graphFacts x bits checked
        exact recoverLeafAnswer_of_complement x valid bits faceOK (leafComplement x bits valid nonstart degree)
    · exact recoverLeafAnswer_invalid x (Bool.eq_false_iff.mpr valid) answer

end TFNP.Tucker
