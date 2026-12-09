import TFNP.Reductions.TuckerToLeaf.DistinctCofaces
import TFNP.Reductions.TuckerToLeaf.StartDegree

/-! # Compare encoded Leaf degrees with the geometry of the parity graph -/

namespace TFNP.Tucker

open PTime.Encoding

private theorem downwardFaces_dimension {x : Instance} {face neighbor : LatticeFace}
    (member : neighbor ∈ downwardFaces x.bounds face (faceCarrier x.bounds face) (faceSignedVertices (x, face))) :
    faceDimension neighbor + 1 = faceDimension face := by
  have enabled : faceDimension face = (faceCarrier x.bounds face).1 ∧ 2 ≤ face.length := by
    by_contra h
    simp [downwardFaces, h] at member
  obtain ⟨i, fits, _, eq⟩ := (mem_downwardFaces x face neighbor _ enabled.1 enabled.2).mp member
  rw [← eq, canonicalFace_dim]
  unfold faceDimension
  rw [List.length_eraseIdx_of_lt fits]
  omega

private theorem upwardFaces_nodup {bounds : List Nat} {face : LatticeFace} (nonempty : face ≠ [])
    (carrier : Nat × Bool) (sign : Option Bool) : (upwardFaces bounds face carrier sign).Nodup := by
  cases sign with
  | none => simp [upwardFaces]
  | some wanted =>
    simp only [upwardFaces]
    split
    · exact cofacesInCarrier_nodup bounds face nonempty _
    · split
      · split
        · apply cofacesInCarrier_nodup
          cases wanted with
          | false =>
            change reflectFace bounds face ≠ []
            intro eq
            apply nonempty
            have length := reflectFace_length bounds face
            rw [eq, List.length_nil] at length
            exact List.length_eq_zero_iff.mp length.symm
          | true => exact nonempty
        · exact cofacesInCarrier_nodup bounds face nonempty _
      · simp

theorem incidentFaces_nodup {x : Instance} (valid : x.valid .grid = true) (face : LatticeFace) :
    (incidentFaces (x, face)).Nodup := by
  simp only [incidentFaces]
  split
  · rename_i checked
    obtain ⟨good, pos⟩ := Bool.and_eq_true_iff.mp checked
    apply (downwardFaces_nodup valid good _).append (upwardFaces_nodup (faceValid_nonempty _ _ good) _ _)
    intro q hd hu
    have down := downwardFaces_dimension hd
    have up := upwardFaces_dimension valid good pos hu
    omega
  · simp

private theorem encodeFace_injective_on_valid {x : Instance} {p q : LatticeFace}
    (pOK : faceValid x.bounds p = true) (qOK : faceValid x.bounds q = true)
    (same : encodeFace (x, p) = encodeFace (x, q)) : p = q := by
  have decoded := congrArg (fun bits => decodeFace (x, bits)) same
  rwa [decodeFace_encodeFace x p pOK (faceValid_length_le _ _ pOK),
    decodeFace_encodeFace x q qOK (faceValid_length_le _ _ qOK)] at decoded

private theorem listed_encoded {x : Instance} {face neighbor : LatticeFace}
    (valid : faceValid x.bounds face = true) (fits : (incidentFaces (x, face)).length ≤ 2)
    (member : neighbor ∈ incidentFaces (x, face)) :
    (buildLeaf x).lists (encodeFace (x, face)) (encodeFace (x, neighbor)) = true := by
  have eval := buildLeaf_evaluate x (encodeFace (x, face)) (encodeFace_length x face)
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp member
  have port : graphNeighbor (x, encodeFace (x, face), i) = encodeFace (x, neighbor) := by
    simp [graphNeighbor, graphCandidates_encoded valid, List.getElem?_eq_getElem inside, eq]
  rw [Leaf.Instance.lists, eval.1, eval.2]
  have possible : i = 0 ∨ i = 1 := by omega
  rcases possible with rfl | rfl <;> simp [port]

private theorem encoded_neighbor_iff {x : Instance} (valid : x.valid .grid = true) {face : LatticeFace}
    (faceOK : faceValid x.bounds face = true)
    (size : ∀ f, (incidentFaces (x, f)).length ≤ 2) (code : Bits) :
    code ∈ (buildLeaf x).neighbors (encodeFace (x, face)) ↔
      code ∈ (incidentFaces (x, face)).map (fun f => encodeFace (x, f)) := by
  rw [Leaf.Instance.mem_neighbors]
  constructor
  · intro adjacent
    simp only [Leaf.Instance.adjacent, Bool.and_eq_true, Bool.not_eq_true'] at adjacent
    have different : encodeFace (x, face) ≠ code := fun eq => by simp [eq] at adjacent
    obtain ⟨first, second⟩ := buildLeaf_evaluate x (encodeFace (x, face)) (encodeFace_length x face)
    have listed := adjacent.1.2
    rw [Leaf.Instance.lists, first, second] at listed
    have slots := Bool.or_eq_true_iff.mp listed
    have choice (i : Nat) (port : graphNeighbor (x, encodeFace (x, face), i) = code) :
        code ∈ (incidentFaces (x, face)).map (fun f => encodeFace (x, f)) := by
      simp only [graphNeighbor, graphCandidates_encoded faceOK] at port
      split at port
      · rename_i neighbor read
        exact List.mem_map.mpr ⟨neighbor, List.mem_of_getElem? read, port⟩
      · exact (different port).elim
    exact slots.elim (fun h => choice 0 (beq_iff_eq.mp h)) (fun h => choice 1 (beq_iff_eq.mp h))
  · intro member
    obtain ⟨neighbor, edge, rfl⟩ := List.mem_map.mp member
    have neighborOK := incidentFaces_valid x face neighbor (validGrid_positive valid) edge
    have ne : encodeFace (x, face) ≠ encodeFace (x, neighbor) :=
      fun eq => incidentFaces_ne_self valid edge (encodeFace_injective_on_valid faceOK neighborOK eq).symm
    have forward := listed_encoded faceOK (size face) edge
    have backward := listed_encoded neighborOK (size neighbor) (incidentFaces_reciprocal valid edge)
    simp [Leaf.Instance.adjacent, ne, forward, backward]

theorem mutualGraphNeighbors_encoded_length {x : Instance} (valid : x.valid .grid = true) {face : LatticeFace}
    (faceOK : faceValid x.bounds face = true) (size : ∀ f, (incidentFaces (x, f)).length ≤ 2) :
    (mutualGraphNeighbors (x, encodeFace (x, face))).length = (incidentFaces (x, face)).length := by
  rw [← buildLeaf_neighbors x _ (encodeFace_length x face)]
  have distinct : ((incidentFaces (x, face)).map (fun f => encodeFace (x, f))).Nodup := by
    apply (incidentFaces_nodup valid face).map_on
    intro a ha b hb same
    exact encodeFace_injective_on_valid (incidentFaces_valid x face a (validGrid_positive valid) ha)
      (incidentFaces_valid x face b (validGrid_positive valid) hb) same
  have permutation := (List.perm_ext_iff_of_nodup ((buildLeaf x).neighbors_nodup (encodeFace (x, face))) distinct).mpr
    (encoded_neighbor_iff valid faceOK size)
  simpa only [List.length_map] using permutation.length_eq

end TFNP.Tucker
