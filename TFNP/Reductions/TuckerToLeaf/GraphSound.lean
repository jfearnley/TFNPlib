import TFNP.Reductions.TuckerToLeaf.FaceSymmetry
import TFNP.Reductions.TuckerToLeaf.FaceRecovery

/-! # The local graph operations preserve valid face codes -/

namespace TFNP.Tucker

theorem faceSignedVertices_index (x : Instance) (face : LatticeFace) (item : SignedVertex)
    (member : item ∈ faceSignedVertices (x, face)) : item.2 < face.length := by
  have unsorted := (sortSignedVertices_perm _).mem_iff.mp member
  obtain ⟨⟨point, index⟩, occurrence, rfl⟩ := List.mem_map.mp unsorted
  have read := List.mk_mem_zipIdx_iff_getElem?.mp occurrence
  exact (List.getElem?_eq_some_iff.mp read).choose

private theorem cofacesInCarrier_valid (bounds : List Nat) (face : LatticeFace) (carrier : Nat × Bool)
    (neighbor : LatticeFace) (member : neighbor ∈ cofacesInCarrier bounds face carrier) : faceValid bounds neighbor = true := by
  obtain ⟨⟨higher, i⟩, _, emitted⟩ := List.mem_filterMap.mp member
  change (if faceValid bounds higher && faceCarrier bounds higher == carrier then
    some (canonicalFace bounds higher) else none) = some neighbor at emitted
  split at emitted
  · rename_i tests
    obtain rfl := Option.some.inj emitted
    exact canonicalFace_valid bounds higher (Bool.and_eq_true_iff.mp tests).1
  · contradiction

private theorem upwardFaces_valid (bounds : List Nat) (face : LatticeFace) (carrier : Nat × Bool) (sign : Option Bool)
    (neighbor : LatticeFace) (member : neighbor ∈ upwardFaces bounds face carrier sign) : faceValid bounds neighbor = true := by
  cases sign with
  | none => simp [upwardFaces] at member
  | some wanted =>
    simp only [upwardFaces] at member
    split at member
    · exact cofacesInCarrier_valid bounds face carrier neighbor member
    · split at member
      · split at member
        · exact cofacesInCarrier_valid bounds _ _ neighbor member
        · exact cofacesInCarrier_valid bounds face _ neighbor member
      · exact (List.not_mem_nil member).elim

private theorem downwardFaces_valid (x : Instance) (face : LatticeFace) (carrier : Nat × Bool)
    (valid : faceValid x.bounds face = true) (positive : ∀ b ∈ x.bounds, 0 < b)
    (neighbor : LatticeFace) (member : neighbor ∈ downwardFaces x.bounds face carrier (faceSignedVertices (x, face))) :
    faceValid x.bounds neighbor = true := by
  simp only [downwardFaces] at member
  split at member
  · rename_i enabled
    have length := of_decide_eq_true (Bool.and_eq_true_iff.mp enabled).2
    obtain ⟨i, _, emitted⟩ := List.mem_filterMap.mp member
    cases position : (faceSignedVertices (x, face))[i]? with
    | none => simp [position] at emitted
    | some entry =>
      have fits := faceSignedVertices_index x face entry (List.mem_of_getElem? position)
      have eq : canonicalFace x.bounds (face.eraseIdx entry.2) = neighbor := by simpa [position] using emitted
      subst neighbor
      apply canonicalFace_valid
      apply faceValid_sublist _ face _ valid (List.eraseIdx_sublist face entry.2) _ positive
      have remainder := List.length_eraseIdx_of_lt fits
      intro empty
      rw [empty, List.length_nil] at remainder
      omega
  · exact (List.not_mem_nil member).elim

theorem incidentFaces_valid (x : Instance) (face neighbor : LatticeFace) (positive : ∀ b ∈ x.bounds, 0 < b)
    (member : neighbor ∈ incidentFaces (x, face)) : faceValid x.bounds neighbor = true := by
  simp only [incidentFaces] at member
  split at member
  · rename_i enabled
    have checked := (Bool.and_eq_true_iff.mp enabled).1
    rcases List.mem_append.mp member with down | up
    · exact downwardFaces_valid x face _ checked positive neighbor down
    · exact upwardFaces_valid x.bounds face _ _ neighbor up
  · exact (List.not_mem_nil member).elim

end TFNP.Tucker
