import Mathlib.Data.List.Perm.Basic
import TFNP.Reductions.TuckerToLeaf.ParityGraph

/-! # Relate a port in label order to the same facet in lattice order -/

namespace TFNP.Tucker

def vertexLabel (x : Instance) (p : LatticePoint) : SignedLabel := normalizedLabel (x, p.zip x.bounds)

private def labelsInPointOrder (x : Instance) (face : LatticeFace) : List SignedVertex :=
  face.zipIdx.map fun (p, i) => (vertexLabel x p, i)

private theorem labelsInPointOrder_map (x : Instance) (face : LatticeFace) :
    (labelsInPointOrder x face).map Prod.fst = face.map (vertexLabel x) := by
  calc
    _ = ((face.zipIdx).map Prod.fst).map (vertexLabel x) := by
      simp only [labelsInPointOrder, List.map_map]
      rfl
    _ = _ := by rw [List.zipIdx_map_fst]

theorem faceLabels_perm (x : Instance) (face : LatticeFace) :
    ((faceSignedVertices (x, face)).map Prod.fst).Perm (face.map (vertexLabel x)) := by
  rw [← labelsInPointOrder_map]
  exact (sortSignedVertices_perm _).map Prod.fst

theorem faceSignedVertices_indices (x : Instance) (face : LatticeFace) :
    ((faceSignedVertices (x, face)).map Prod.snd).Perm (List.range' 0 face.length) := by
  have h := (sortSignedVertices_perm (labelsInPointOrder x face)).map Prod.snd
  have order : (labelsInPointOrder x face).map Prod.snd = List.range' 0 face.length := by
    unfold labelsInPointOrder
    rw [← List.zipIdx_map_snd 0 face, List.map_map]
    rfl
  rwa [order] at h

theorem faceLabels_erase_perm (x : Instance) (face : LatticeFace) (port : Nat) (vertex : SignedVertex)
    (read : (faceSignedVertices (x, face))[port]? = some vertex) :
    (((faceSignedVertices (x, face.eraseIdx vertex.2)).map Prod.fst)).Perm
      (((faceSignedVertices (x, face)).map Prod.fst).eraseIdx port) := by
  have sorting : (faceSignedVertices (x, face)).Perm (labelsInPointOrder x face) := sortSignedVertices_perm _
  have listed := sorting.mem_iff.mp (List.mem_of_getElem? read)
  obtain ⟨⟨p, i⟩, original, rfl⟩ := List.mem_map.mp listed
  have point := List.mk_mem_zipIdx_iff_getElem?.mp original
  have lookup : (labelsInPointOrder x face)[i]? = some (vertexLabel x p, i) := by
    have ⟨inRange, eq⟩ := List.getElem?_eq_some_iff.mp point
    have fits : i < (labelsInPointOrder x face).length := by simpa [labelsInPointOrder] using inRange
    rw [List.getElem?_eq_getElem fits]
    simp only [labelsInPointOrder, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, eq]
  have permutation := ((List.perm_eraseIdx_of_getElem?_eq (read.trans lookup.symm)).mpr sorting).map Prod.fst
  have erasable : ((labelsInPointOrder x face).eraseIdx i).map Prod.fst = (face.eraseIdx i).map (vertexLabel x) := by
    rw [← List.eraseIdx_map, labelsInPointOrder_map, List.eraseIdx_map]
  rw [erasable, ← List.eraseIdx_map] at permutation
  exact (faceLabels_perm x _).trans permutation.symm

theorem alternating_sorted_transfer (a b : List SignedLabel) (sign : Bool)
    (aSorted : a.Pairwise (fun a b => a.1 ≤ b.1)) (bSorted : b.Pairwise (fun a b => a.1 ≤ b.1))
    (permutation : a.Perm b) (alternating : alternatingLabels sign a = true) : alternatingLabels sign b = true := by
  have distinct := alternatingLabels_distinct alternating
  have equal := List.Perm.eq_of_pairwise
    (fun u v hu hv uv vu => List.inj_on_of_nodup_map distinct hu (permutation.symm.mem_iff.mp hv)
      (Nat.le_antisymm uv vu)) aSorted bSorted permutation
  exact equal ▸ alternating

theorem alternatingSign_of_alternatingLabels (labels : List SignedLabel) (sign : Bool)
    (nonempty : labels ≠ []) (alternating : alternatingLabels sign labels = true) : alternatingSign labels = some sign := by
  cases labels with
  | nil => contradiction
  | cons first rest =>
    have head : first.2 = sign := by
      have alt := (Bool.and_eq_true_iff.mp alternating).1
      exact ((alternatingFrom_iff _ _).mp alt).1 first.2 (by simp)
    simp only [alternatingSign, head, alternating, ↓reduceIte]

theorem signedPort_facetSign (x : Instance) (face : LatticeFace) (sign : Bool) (port : Nat)
    (long : 2 ≤ face.length) (vertex : SignedVertex) (entry : (faceSignedVertices (x, face))[port]? = some vertex)
    (used : port ∈ signedFacetPorts sign ((faceSignedVertices (x, face)).map Prod.fst)) :
    alternatingSign ((faceSignedVertices (x, face.eraseIdx vertex.2)).map Prod.fst) = some sign := by
  let labels := (faceSignedVertices (x, face)).map Prod.fst
  let facetLabels := (faceSignedVertices (x, face.eraseIdx vertex.2)).map Prod.fst
  have portAccepted := (List.mem_filter.mp used).2
  have source := (faceSignedVertices_ordered x face).sublist (List.eraseIdx_sublist labels port)
  have dest := faceSignedVertices_ordered x (face.eraseIdx vertex.2)
  have permutation := faceLabels_erase_perm x face port vertex entry
  have alternates : alternatingLabels sign facetLabels = true :=
    alternating_sorted_transfer _ _ sign source dest permutation.symm portAccepted
  refine alternatingSign_of_alternatingLabels _ sign ?_ alternates
  have width : labels.length = face.length := by simp [labels, faceSignedVertices_length]
  have fits : port < labels.length := List.mem_range.mp (List.mem_filter.mp used).1
  have atLeast : 0 < facetLabels.length := by
    have lengths := permutation.length_eq
    change facetLabels.length = (labels.eraseIdx port).length at lengths
    rw [List.length_eraseIdx_of_lt fits, width] at lengths
    omega
  exact List.length_pos_iff.mp atLeast

theorem alternatingLabels_of_alternatingSign (labels : List SignedLabel) (sign : Bool)
    (agrees : alternatingSign labels = some sign) : alternatingLabels sign labels = true := by
  cases labels with
  | nil => contradiction
  | cons first rest =>
    simp only [alternatingSign] at agrees
    split at agrees
    · rename_i alternating
      obtain rfl := Option.some.inj agrees
      exact alternating
    · contradiction

theorem facetSign_has_signedPort (x : Instance) (face : LatticeFace) (sign : Bool) (i : Nat)
    (fits : i < face.length)
    (alternates : alternatingSign ((faceSignedVertices (x, face.eraseIdx i)).map Prod.fst) = some sign) :
    ∃ port vertex, (faceSignedVertices (x, face))[port]? = some vertex ∧ vertex.2 = i ∧
      port ∈ signedFacetPorts sign ((faceSignedVertices (x, face)).map Prod.fst) := by
  let vertex : SignedVertex := (vertexLabel x face[i], i)
  have listed : vertex ∈ labelsInPointOrder x face :=
    List.mem_map.mpr ⟨(face[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem fits), rfl⟩
  have sorting : (faceSignedVertices (x, face)).Perm (labelsInPointOrder x face) := sortSignedVertices_perm _
  obtain ⟨port, width, lookup⟩ := List.mem_iff_getElem.mp (sorting.mem_iff.mpr listed)
  have read : (faceSignedVertices (x, face))[port]? = some vertex := by
    rw [List.getElem?_eq_getElem width, lookup]
  refine ⟨port, vertex, read, rfl, ?_⟩
  have source := faceSignedVertices_ordered x (face.eraseIdx i)
  have dest := (faceSignedVertices_ordered x face).sublist
    (List.eraseIdx_sublist ((faceSignedVertices (x, face)).map Prod.fst) port)
  have permutation := faceLabels_erase_perm x face port vertex read
  have alternating := alternating_sorted_transfer _ _ sign source dest permutation
    (alternatingLabels_of_alternatingSign _ _ alternates)
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by simpa only [List.length_map] using width), alternating⟩

theorem mem_downwardFaces (x : Instance) (face neighbor : LatticeFace) (carrier : Nat × Bool)
    (full : faceDimension face = carrier.1) (long : 2 ≤ face.length) :
    neighbor ∈ downwardFaces x.bounds face carrier (faceSignedVertices (x, face)) ↔
      ∃ i, i < face.length ∧ alternatingSign ((faceSignedVertices (x, face.eraseIdx i)).map Prod.fst) = some carrier.2 ∧
        canonicalFace x.bounds (face.eraseIdx i) = neighbor := by
  simp only [downwardFaces, full, beq_self_eq_true, long, Bool.true_and]
  constructor
  · intro member
    obtain ⟨port, used, emitted⟩ := List.mem_filterMap.mp member
    cases read : (faceSignedVertices (x, face))[port]? with
    | none => simp [read] at emitted
    | some vertex =>
      have sortedVertex := List.mem_of_getElem? read
      have unsorted : (faceSignedVertices (x, face)).Perm (labelsInPointOrder x face) := sortSignedVertices_perm _
      obtain ⟨⟨_, index⟩, original, rfl⟩ := List.mem_map.mp (unsorted.mem_iff.mp sortedVertex)
      have width := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp original)).choose
      exact ⟨index, width, signedPort_facetSign x face carrier.2 port long _ read used, by simpa [read] using emitted⟩
  · rintro ⟨i, fits, sign, rfl⟩
    obtain ⟨port, vertex, read, original, used⟩ := facetSign_has_signedPort x face carrier.2 i fits sign
    exact List.mem_filterMap.mpr ⟨port, used, by simp [read, original]⟩

end TFNP.Tucker
