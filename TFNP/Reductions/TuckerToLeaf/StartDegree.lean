import TFNP.Reductions.TuckerToLeaf.StartCofaces
import TFNP.Reductions.TuckerToLeaf.Synthesis

/-! # The distinguished wire vertex is a leaf -/

namespace TFNP.Tucker

open PTime.Encoding

theorem graphCandidates_encoded {x : Instance} {face : LatticeFace} (valid : faceValid x.bounds face = true) :
    graphCandidates (x, encodeFace (x, face)) = incidentFaces (x, face) := by
  rw [graphCandidates, decodeFace_encodeFace x face valid (faceValid_length_le _ _ valid)]
  simp

private theorem encodedFaces_eq {x : Instance} {a b : LatticeFace}
    (aOK : faceValid x.bounds a = true) (bOK : faceValid x.bounds b = true)
    (same : encodeFace (x, a) = encodeFace (x, b)) : a = b := by
  have decoded := congrArg (fun bits => decodeFace (x, bits)) same
  rw [decodeFace_encodeFace x a aOK (faceValid_length_le _ _ aOK),
    decodeFace_encodeFace x b bOK (faceValid_length_le _ _ bOK)] at decoded
  exact decoded

private theorem start_return_port {x : Instance} (valid : x.valid .grid = true) {neighbor : LatticeFace}
    (member : neighbor ∈ incidentFaces (x, startFace x.bounds)) :
    ∃ slot, slot < 2 ∧ graphNeighbor (x, encodeFace (x, neighbor), slot) = encodeFace (x, startFace x.bounds) := by
  let face := startFace x.bounds
  have reverse : face ∈ incidentFaces (x, neighbor) := incidentFaces_reciprocal valid member
  obtain ⟨good, pos⟩ := incidentFaces_checked reverse
  have dim : faceDimension face = 0 := by
    rcases h : x.bounds with _ | ⟨b, tail⟩
    · exact (validGrid_nonempty valid h).elim
    · simp [face, h, startFace, faceDimension]
  have downOrUp : face ∈ downwardFaces x.bounds neighbor (faceCarrier x.bounds neighbor) (faceSignedVertices (x, neighbor)) ∨
      face ∈ upwardFaces x.bounds neighbor (faceCarrier x.bounds neighbor) (faceSign x neighbor) := by
    simpa [incidentFaces, good, pos] using reverse
  have downward := downOrUp.resolve_right fun up => by
    have moved := upwardFaces_dimension valid good pos up
    omega
  obtain ⟨i, hi, found⟩ := List.mem_iff_getElem.mp downward
  have exactSlot : (incidentFaces (x, neighbor))[i]? = some face := by
    simp only [incidentFaces, good, pos, Bool.and_true, ↓reduceIte, List.getElem?_append_left hi]
    rw [List.getElem?_eq_getElem hi, found]
  refine ⟨i, hi.trans_le (downwardFaces_length_le_two x neighbor _), ?_⟩
  have candidates : graphCandidates (x, encodeFace (x, neighbor)) = incidentFaces (x, neighbor) := graphCandidates_encoded good
  simp [graphNeighbor, candidates, exactSlot, face]

theorem startDegree {x : Instance} (valid : x.valid .grid = true) :
    (mutualGraphNeighbors (x, encodeFace (x, startFace x.bounds))).length = 1 := by
  let face := startFace x.bounds
  let zero := encodeFace (x, face)
  have good := startFace_valid x.bounds (validGrid_nonempty valid) (validGrid_positive valid)
  obtain ⟨neighbor, singleton⟩ := List.length_eq_one_iff.mp (incidentFaces_start_length valid)
  have member : neighbor ∈ incidentFaces (x, face) := by change neighbor ∈ incidentFaces (x, startFace x.bounds); simp [singleton]
  let code := encodeFace (x, neighbor)
  have otherGood := incidentFaces_valid x face neighbor (validGrid_positive valid) member
  have different : zero ≠ code := fun eq => incidentFaces_ne_self valid member (encodedFaces_eq good otherGood eq).symm
  have candidates : graphCandidates (x, zero) = [neighbor] := by rw [graphCandidates_encoded good]; exact singleton
  have first : graphNeighbor (x, zero, 0) = code := by simp [graphNeighbor, candidates, code]
  have second : graphNeighbor (x, zero, 1) = zero := by simp [graphNeighbor, candidates]
  obtain ⟨i, fits, returnPort⟩ := start_return_port valid member
  have zeroW := encodeFace_length x face
  have otherW := encodeFace_length x neighbor
  obtain ⟨evalFirst, evalSecond⟩ := buildLeaf_evaluate x zero zeroW
  obtain ⟨backFirst, backSecond⟩ := buildLeaf_evaluate x code otherW
  rw [first] at evalFirst
  rw [second] at evalSecond
  have listed : (buildLeaf x).lists zero code = true := by
    rw [Leaf.Instance.lists, evalFirst]
    simp
  have returned : (buildLeaf x).lists code zero = true := by
    have slots : i = 0 ∨ i = 1 := by omega
    rcases slots with rfl | rfl
    · rw [Leaf.Instance.lists, backFirst, show graphNeighbor (x, code, 0) = zero from returnPort]
      simp
    · rw [Leaf.Instance.lists, backSecond, show graphNeighbor (x, code, 1) = zero from returnPort]
      simp
  have connected : (buildLeaf x).adjacent zero code = true := by
    simp [Leaf.Instance.adjacent, different, listed, returned]
  have count : ((buildLeaf x).neighbors zero).length = 1 := by
    have self : (buildLeaf x).adjacent zero zero = false := by simp [Leaf.Instance.adjacent]
    rw [Leaf.Instance.neighbors, evalFirst, evalSecond, connected, self]
    simp
  rw [buildLeaf_neighbors x zero zeroW] at count
  exact count

end TFNP.Tucker
