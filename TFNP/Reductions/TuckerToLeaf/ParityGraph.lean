import TFNP.Reductions.TuckerToLeaf.FaceGeometry
import TFNP.Reductions.TuckerToLeaf.LabelPrograms
import TFNP.Reductions.TuckerToLeaf.FacetPrograms

/-!
# Local neighbor enumeration for the Tucker parity graph

Boundary faces are represented by their positive-carrier member of the
antipodal pair. A downward edge drops one vertex from a full-dimensional
face. An upward edge uses the sign of an alternating facet to select its
coface. At the top of the flag, a negative sign uses the reflected facet
to enter the copy of the box represented in the graph.

## References

Prescott and Su, Sections 2 and 3 of
[A constructive proof of Ky Fan's generalization of Tucker's lemma](https://doi.org/10.1016/j.jcta.2004.12.005).
-/

namespace TFNP.Tucker

def reflectPoint (bounds : List Nat) (point : LatticePoint) : LatticePoint :=
  (point.zip bounds).map (fun (v, b) => 2 * b - v)

def reflectFace (bounds : List Nat) (face : LatticeFace) : LatticeFace :=
  (face.map (reflectPoint bounds)).reverse

def canonicalFace (bounds : List Nat) (face : LatticeFace) : LatticeFace :=
  if (faceCarrier bounds face).2 then face else reflectFace bounds face

def startFace (bounds : List Nat) : LatticeFace :=
  match bounds with
  | [] => []
  | b :: rest => [2 * b :: rest]

private theorem midpoint_spans (bounds : List Nat) :
    axisSpans bounds bounds bounds = bounds.map (fun b => ⟨b, b, b⟩) := by
  induction bounds with
  | nil => rfl
  | cons b rest ih => exact congrArg (AxisSpan.mk b b b :: ·) ih

theorem startFace_carrier (bounds : List Nat) (nonempty : bounds ≠ [])
    (positive : ∀ b ∈ bounds, 0 < b) : faceCarrier bounds (startFace bounds) = (0, true) := by
  cases bounds with
  | nil => contradiction
  | cons b rest =>
    have pos := positive b (by simp)
    have spans : faceSpans (b :: rest) (startFace (b :: rest)) =
        ⟨2 * b, 2 * b, b⟩ :: rest.map (fun a => ⟨a, a, a⟩) :=
      congrArg (AxisSpan.mk (2 * b) (2 * b) b :: ·) (midpoint_spans rest)
    have inactive : farthestSide (rest.map (fun a => ⟨a, a, a⟩)) = none := by
      apply (farthestSide_none _).mpr
      intro axis member
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      simp [AxisSpan.side]
    have right : b < 2 * b := by omega
    simp [faceCarrier, spans, boundaryCarrier, AxisSpan.wall, farthestSide, inactive, AxisSpan.side, right,
      not_lt_of_ge right.le]

theorem startFace_valid (bounds : List Nat) (nonempty : bounds ≠ [])
    (positive : ∀ b ∈ bounds, 0 < b) : faceValid bounds (startFace bounds) = true := by
  cases bounds with
  | nil => contradiction
  | cons b rest =>
    have allWithin (xs : List Nat) : (xs.zip xs).all (fun (a, k) => decide (a ≤ 2*k)) = true := by
      induction xs with
      | nil => rfl
      | cons a tail ih =>
        have le : a ≤ 2*a := by omega
        simp [le, ih]
    have pos := positive b (by simp)
    have spans : faceSpans (b :: rest) (startFace (b :: rest)) =
        ⟨2 * b, 2 * b, b⟩ :: rest.map (fun a => ⟨a, a, a⟩) :=
      congrArg (AxisSpan.mk (2 * b) (2 * b) b :: ·) (midpoint_spans rest)
    simp only [faceValid, List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_cons, List.all_nil,
      Bool.and_true, startFace, List.tail_cons, List.zip_nil_right]
    change (pointWithin (b :: rest) (2 * b :: rest) && (faceSpans (b :: rest) [2 * b :: rest]).all spansValid) = true
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp [pointWithin, allWithin]
    · rw [show faceSpans (b :: rest) [2 * b :: rest] = _ from spans]
      apply List.all_eq_true.mpr
      intro axis mem
      have good : axis.Valid := by
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨pos, le_rfl, le_rfl, Nat.le_succ _⟩
        · obtain ⟨a, member, rfl⟩ := List.mem_map.mp later
          exact ⟨positive a (List.mem_cons_of_mem b member), le_rfl, (by omega : a ≤ 2 * a), Nat.le_succ _⟩
      simp only [spansValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨good.1, good.2.1⟩, good.2.2.1⟩, good.2.2.2⟩

def faceSignedVertices (input : Instance × LatticeFace) : List SignedVertex :=
  let (x, face) := input
  sortSignedVertices (face.zipIdx.map fun (p, i) => (normalizedLabel (x, p.zip x.bounds), i))

theorem faceSignedVertices_length (x : Instance) (face : LatticeFace) :
    (faceSignedVertices (x, face)).length = face.length := by
  simpa only [faceSignedVertices, List.length_map, List.length_zipIdx] using
    (sortSignedVertices_perm (face.zipIdx.map fun (p, i) => (normalizedLabel (x, p.zip x.bounds), i))).length_eq

theorem faceSignedVertices_ordered (x : Instance) (face : LatticeFace) :
    ((faceSignedVertices (x, face)).map Prod.fst).Pairwise (fun a b => a.1 ≤ b.1) :=
  List.pairwise_map.mpr (sortSignedVertices_ordered _)

def alternatingSign (labels : List SignedLabel) : Option Bool :=
  match labels with
  | [] => none
  | first :: _ => if alternatingLabels first.2 labels then some first.2 else none

def faceDimension (face : LatticeFace) : Nat := face.length - 1

def downwardFaces (bounds : List Nat) (face : LatticeFace) (carrier : Nat × Bool)
    (vertices : List SignedVertex) : List LatticeFace :=
  if faceDimension face == carrier.1 && 2 ≤ face.length then
    (signedFacetPorts carrier.2 (vertices.map Prod.fst)).filterMap fun i =>
      (vertices[i]?).map fun (_, original) => canonicalFace bounds (face.eraseIdx original)
  else []

theorem downwardFaces_length_eq (bounds : List Nat) (face : LatticeFace) (carrier : Nat × Bool)
    (full : faceDimension face = carrier.1) (long : 2 ≤ face.length) (vertices : List SignedVertex) :
    (downwardFaces bounds face carrier vertices).length =
      (signedFacetPorts carrier.2 (vertices.map Prod.fst)).length := by
  simp only [downwardFaces, full, beq_self_eq_true, long, Bool.true_and]
  have every (i : Nat) (mem : i ∈ signedFacetPorts carrier.2 (vertices.map Prod.fst)) : i < vertices.length := by
    simpa only [signedFacetPorts, List.mem_filter, List.mem_range, List.length_map] using
      (List.mem_filter.mp mem).1
  apply Nat.le_antisymm (List.length_filterMap_le _ _)
  by_contra! short
  obtain ⟨i, port, none⟩ := List.length_filterMap_lt_length_iff_exists.mp short
  simp [List.getElem?_eq_getElem (every i port)] at none

theorem downwardFaces_length_le_two (x : Instance) (face : LatticeFace) (carrier : Nat × Bool) :
    (downwardFaces x.bounds face carrier (faceSignedVertices (x, face))).length ≤ 2 := by
  simp only [downwardFaces]
  split
  · rename_i enabled
    let labels := (faceSignedVertices (x, face)).map Prod.fst
    have long : 2 ≤ labels.length := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at enabled
      simpa [labels, faceSignedVertices_length] using enabled.2
    have sorted := faceSignedVertices_ordered x face
    apply (List.length_filterMap_le _ _).trans
    change (signedFacetPorts carrier.2 labels).length ≤ 2
    by_cases complement : hasComplement labels = true
    · exact signedFacetPorts_length_le_two_of_complement _ _ complement
    · have clean := Bool.eq_false_iff.mpr complement
      by_cases chain : (labels.map Prod.snd).IsChain (· ≠ ·)
      · rw [signedFacetPorts_of_alternating _ _ long sorted clean chain]
        decide
      · by_cases ports : signedFacetPorts carrier.2 labels = []
        · simp [ports]
        · rw [signedFacetPorts_of_almost_alternating _ _ sorted clean chain ports]
  · simp

def cofacesInCarrier (bounds : List Nat) (face : LatticeFace) (carrier : Nat × Bool) : List LatticeFace :=
  (unitCofaceCandidates face).filterMap fun (higher, _) =>
    if faceValid bounds higher && faceCarrier bounds higher == carrier then
      some (canonicalFace bounds higher)
    else none

theorem mem_cofacesInCarrier (bounds : List Nat) (face neighbor : LatticeFace) (carrier : Nat × Bool)
    (nonempty : face ≠ []) (codimension : face.length = carrier.1) :
    neighbor ∈ cofacesInCarrier bounds face carrier ↔
      ∃ higher i, i < higher.length ∧ higher.eraseIdx i = face ∧ faceValid bounds higher = true ∧
        faceCarrier bounds higher = carrier ∧ canonicalFace bounds higher = neighbor := by
  unfold cofacesInCarrier
  constructor
  · intro member
    obtain ⟨⟨higher, i⟩, candidate, emitted⟩ := List.mem_filterMap.mp member
    obtain ⟨fits, erased⟩ := unitCofaceCandidate_erase candidate
    by_cases valid : faceValid bounds higher = true
    · by_cases carries : faceCarrier bounds higher = carrier
      · have eq : canonicalFace bounds higher = neighbor := by simpa [valid, carries] using emitted
        exact ⟨higher, i, fits, erased, valid, carries, eq⟩
      · simp [valid, carries] at emitted
    · simp [valid] at emitted
  · rintro ⟨higher, i, fits, erased, valid, carries, rfl⟩
    have faceLen : 0 < face.length := List.length_pos_iff.mpr nonempty
    have length : face.length = higher.length - 1 := by rw [← erased, List.length_eraseIdx_of_lt fits]
    have full : (faceCarrier bounds higher).1 = higher.length - 1 := by rw [carries, ← codimension, length]
    have generated := fullFace_generated bounds higher valid (by omega) full i fits
    apply List.mem_filterMap.mpr
    exact ⟨(higher, i), erased ▸ generated, by simp [valid, carries]⟩

def upwardFaces (bounds : List Nat) (face : LatticeFace) (carrier : Nat × Bool)
    (sign : Option Bool) : List LatticeFace :=
  match sign with
  | none => []
  | some wanted =>
    let dimension := faceDimension face
    if dimension + 1 == carrier.1 && wanted == carrier.2 then cofacesInCarrier bounds face carrier
    else if dimension == carrier.1 && dimension < bounds.length then
      if dimension + 1 == bounds.length then
        let facet := if wanted then face else reflectFace bounds face
        cofacesInCarrier bounds facet (bounds.length, true)
      else cofacesInCarrier bounds face (dimension + 1, wanted)
    else []

def incidentFaces (input : Instance × LatticeFace) : List LatticeFace :=
  let (x, face) := input
  let carrier := faceCarrier x.bounds face
  if faceValid x.bounds face && carrier.2 then
    let labels := faceSignedVertices (x, face)
    downwardFaces x.bounds face carrier labels ++
      upwardFaces x.bounds face carrier (alternatingSign (labels.map Prod.fst))
  else []

end TFNP.Tucker
