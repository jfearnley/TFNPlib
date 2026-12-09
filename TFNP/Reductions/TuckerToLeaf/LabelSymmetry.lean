import TFNP.Reductions.TuckerToLeaf.CarrierIncidence
import TFNP.Reductions.TuckerToLeaf.FacetIncidence

/-! # Alternating labels in the antipodal quotient of the boundary -/

namespace TFNP.Tucker

abbrev faceLabels (x : Instance) (face : LatticeFace) : List SignedLabel :=
  (faceSignedVertices (x, face)).map Prod.fst

abbrev faceSign (x : Instance) (face : LatticeFace) : Option Bool :=
  alternatingSign (faceLabels x face)

theorem validGrid_nonempty {x : Instance} (valid : x.valid .grid = true) : x.bounds ≠ [] := by
  simp [Instance.valid, Variant.usesSquare] at valid
  exact valid.1.1.1.1

theorem validGrid_positive {x : Instance} (valid : x.valid .grid = true) : ∀ b ∈ x.bounds, 0 < b := by
  simp [Instance.valid, Variant.usesSquare] at valid
  exact valid.1.1.1.2

theorem faceLabels_axis (x : Instance) (face : LatticeFace) (nonempty : x.bounds ≠ []) :
    ∀ a ∈ faceLabels x face, a.1 < x.bounds.length := by
  intro a ha
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ((faceLabels_perm x face).mem_iff.mp ha)
  exact normalizedLabel_axis x (p.zip x.bounds) nonempty

theorem fullInterior_not_alternating (x : Instance) (face : LatticeFace) (nonempty : x.bounds ≠ [])
    (dim : faceDimension face = x.bounds.length) : faceSign x face = none := by
  cases h : faceSign x face with
  | none => rfl
  | some sign =>
    have alt := alternatingLabels_of_alternatingSign (faceLabels x face) sign h
    have count := alternatingLabels_length_le alt (faceLabels_axis x face nonempty)
    simp only [List.length_map, faceSignedVertices_length] at count
    have axes : 0 < x.bounds.length := List.length_pos_iff.mpr nonempty
    unfold faceDimension at dim
    omega

private theorem vertexLabel_reflect (x : Instance) (valid : x.valid .grid = true) (face : LatticeFace)
    (validF : faceValid x.bounds face = true) (wall : (faceCarrier x.bounds face).1 < x.bounds.length)
    (p : LatticePoint) (hp : p ∈ face) :
    vertexLabel x (reflectPoint x.bounds p) = (vertexLabel x p).flip := by
  have fit := faceValid_point x.bounds face validF p hp
  unfold vertexLabel
  rw [reflectPoint_zip x.bounds p fit.length_eq]
  exact normalizedLabel_reflect x (p.zip x.bounds) (fun q hq => validGrid_positive valid q.2 (List.of_mem_zip hq).2)
    (fun q hq => List.forall₂_zip fit hq) (facePoint_refinedBoundary x.bounds face validF wall p hp)

theorem faceLabels_reflect_perm (x : Instance) (valid : x.valid .grid = true) (face : LatticeFace)
    (validF : faceValid x.bounds face = true) (wall : (faceCarrier x.bounds face).1 < x.bounds.length) :
    (faceLabels x (reflectFace x.bounds face)).Perm ((faceLabels x face).map SignedLabel.flip) := by
  refine (faceLabels_perm x _).trans (List.Perm.trans ?_ ((faceLabels_perm x face).map SignedLabel.flip).symm)
  unfold reflectFace
  rw [List.map_reverse, List.map_map, List.map_map]
  refine (List.reverse_perm _).trans ?_
  apply List.Perm.of_eq
  exact List.map_congr_left fun p hp => vertexLabel_reflect x valid face validF wall p hp

private theorem alternatingFrom_map_not (sign : Bool) (labels : List Bool) :
    alternatingFrom (!sign) (labels.map Bool.not) = alternatingFrom sign labels := by
  induction labels generalizing sign with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> cases sign <;> simp [alternatingFrom, ← ih]

private theorem alternatingLabels_map_flip (sign : Bool) (labels : List SignedLabel) :
    alternatingLabels (!sign) (labels.map SignedLabel.flip) = alternatingLabels sign labels := by
  unfold alternatingLabels
  rw [← List.map_tail, List.zip_map, List.all_map]
  have signs : List.map Prod.snd (List.map SignedLabel.flip labels) = (labels.map Prod.snd).map Bool.not := by
    simp only [List.map_map]
    rfl
  rw [signs, alternatingFrom_map_not]
  rfl

theorem faceSign_reflect_some (x : Instance) (valid : x.valid .grid = true) (face : LatticeFace)
    (validF : faceValid x.bounds face = true) (wall : (faceCarrier x.bounds face).1 < x.bounds.length)
    (sign : Bool) (alternating : faceSign x face = some sign) :
    faceSign x (reflectFace x.bounds face) = some (!sign) := by
  have transferred := faceLabels_reflect_perm x valid face validF wall
  have firstOrder : ((faceLabels x face).map SignedLabel.flip).Pairwise (fun a b => a.1 ≤ b.1) :=
    List.pairwise_map.mpr (faceSignedVertices_ordered x face)
  have mapped : alternatingLabels (!sign) ((faceLabels x face).map SignedLabel.flip) = true := by
    rw [alternatingLabels_map_flip]
    exact alternatingLabels_of_alternatingSign _ _ alternating
  have output := alternating_sorted_transfer _ _ (!sign) firstOrder
    (faceSignedVertices_ordered x (reflectFace x.bounds face)) transferred.symm mapped
  apply alternatingSign_of_alternatingLabels _ _ _ output
  have ne : (reflectFace x.bounds face) ≠ [] := faceValid_nonempty _ _ (reflectFace_valid _ _ validF)
  have size := (List.length_pos_iff.mpr ne)
  rw [← faceSignedVertices_length x (reflectFace x.bounds face), ← List.length_map Prod.fst] at size
  exact List.length_pos_iff.mp size

end TFNP.Tucker
