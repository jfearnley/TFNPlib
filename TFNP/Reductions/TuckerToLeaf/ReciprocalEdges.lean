import TFNP.Reductions.TuckerToLeaf.LabelSymmetry
import TFNP.Reductions.TuckerToLeaf.GraphSound

/-! # Reciprocal edges in the antipodal quotient -/

namespace TFNP.Tucker

structure AlternatingIncidence (x : Instance) (higher facet : LatticeFace) : Prop where
  higherValid : faceValid x.bounds higher = true
  facetValid : faceValid x.bounds facet = true
  full : faceDimension higher = (faceCarrier x.bounds higher).1
  omitted : ∃ i, i < higher.length ∧ higher.eraseIdx i = facet
  matching : faceSign x facet = some (faceCarrier x.bounds higher).2

theorem AlternatingIncidence.lengths {x : Instance} {higher facet : LatticeFace}
    (edge : AlternatingIncidence x higher facet) : higher.length = facet.length + 1 := by
  obtain ⟨i, fits, eq⟩ := edge.omitted
  rw [← eq, List.length_eraseIdx_of_lt fits]
  omega

theorem AlternatingIncidence.carriers {x : Instance} {higher facet : LatticeFace}
    (edge : AlternatingIncidence x higher facet) :
    faceCarrier x.bounds facet = faceCarrier x.bounds higher ∨
      (faceCarrier x.bounds facet).1 = faceDimension facet := by
  have sub : facet.Sublist higher := by
    obtain ⟨i, _, rfl⟩ := edge.omitted
    exact List.eraseIdx_sublist ..
  obtain ⟨le, same⟩ := faceCarrier_sublist_le _ _ _ edge.higherValid edge.facetValid sub
  have lower := faceCarrier_dim_ge _ _ edge.facetValid
  by_cases equal : (faceCarrier x.bounds facet).1 = (faceCarrier x.bounds higher).1
  · exact Or.inl (same equal)
  · right
    have length := edge.lengths
    have full := edge.full
    unfold faceDimension at full lower ⊢
    omega

theorem AlternatingIncidence.reflect {x : Instance} (valid : x.valid .grid = true) {higher facet : LatticeFace}
    (edge : AlternatingIncidence x higher facet) (wall : (faceCarrier x.bounds higher).1 < x.bounds.length) :
    AlternatingIncidence x (reflectFace x.bounds higher) (reflectFace x.bounds facet) := by
  obtain ⟨i, fits, erased⟩ := edge.omitted
  have rank := faceCarrier_reflect_boundary edge.higherValid wall
  have sub := faceCarrier_sublist_le _ _ _ edge.higherValid edge.facetValid
    (erased ▸ List.eraseIdx_sublist higher i)
  refine ⟨reflectFace_valid _ _ edge.higherValid, reflectFace_valid _ _ edge.facetValid, ?_, ?_, ?_⟩
  · rw [rank, faceDimension, reflectFace_length, ← faceDimension]
    exact edge.full
  · refine ⟨higher.length - 1 - i, ?_, ?_⟩
    · rw [reflectFace_length]; omega
    · rw [← reflectFace_eraseIdx _ _ _ fits, erased]
  · rw [rank]
    exact faceSign_reflect_some x valid facet edge.facetValid (sub.1.trans_lt wall) _ edge.matching

private theorem member_incidentFaces {x : Instance} {face neighbor : LatticeFace}
    (valid : faceValid x.bounds face = true) (pos : (faceCarrier x.bounds face).2 = true) :
    neighbor ∈ incidentFaces (x, face) ↔
      neighbor ∈ downwardFaces x.bounds face (faceCarrier x.bounds face) (faceSignedVertices (x, face)) ∨
      neighbor ∈ upwardFaces x.bounds face (faceCarrier x.bounds face) (faceSign x face) := by
  simp [incidentFaces, valid, pos]

theorem incidentFaces_checked {x : Instance} {face neighbor : LatticeFace} (member : neighbor ∈ incidentFaces (x, face)) :
    faceValid x.bounds face = true ∧ (faceCarrier x.bounds face).2 = true := by
  by_contra h
  simp [incidentFaces, Bool.and_eq_true, h] at member

private theorem AlternatingIncidence.down_from_positive {x : Instance} {higher facet : LatticeFace}
    (edge : AlternatingIncidence x higher facet) (pos : (faceCarrier x.bounds higher).2 = true) :
    canonicalFace x.bounds facet ∈ incidentFaces (x, higher) := by
  obtain ⟨i, fits, erased⟩ := edge.omitted
  have length := edge.lengths
  have nonempty := List.length_pos_iff.mpr (faceValid_nonempty _ _ edge.facetValid)
  apply (member_incidentFaces edge.higherValid pos).mpr
  left
  exact (mem_downwardFaces x higher _ _ edge.full (by omega)).mpr ⟨i, fits, erased ▸ edge.matching, by rw [erased]⟩

theorem AlternatingIncidence.down {x : Instance} (valid : x.valid .grid = true) {higher facet : LatticeFace}
    (edge : AlternatingIncidence x higher facet) :
    canonicalFace x.bounds facet ∈ incidentFaces (x, canonicalFace x.bounds higher) := by
  by_cases pos : (faceCarrier x.bounds higher).2 = true
  · simpa only [canonicalFace, pos, ↓reduceIte] using edge.down_from_positive pos
  · have lt : (faceCarrier x.bounds higher).1 < x.bounds.length := by
      have le := faceCarrier_dimension_le _ _ edge.higherValid
      by_contra! h
      exact pos (congrArg Prod.snd (faceCarrier_top edge.higherValid (by omega)))
    obtain ⟨i, _, erased⟩ := edge.omitted
    have sub := faceCarrier_sublist_le _ _ _ edge.higherValid edge.facetValid (erased ▸ List.eraseIdx_sublist higher i)
    have reflected := edge.reflect valid lt
    have nextPos : (faceCarrier x.bounds (reflectFace x.bounds higher)).2 = true := by
      rw [faceCarrier_reflect_boundary edge.higherValid lt]
      simp [Bool.eq_false_iff.mpr pos]
    have neighbor := reflected.down_from_positive nextPos
    rw [canonicalFace_reflect _ _ edge.facetValid ((faceCarrier_nonempty_boundary edge.facetValid).mpr (sub.1.trans_lt lt))] at neighbor
    rw [show canonicalFace x.bounds higher = reflectFace x.bounds higher from ite_eq_right pos]
    exact neighbor

private theorem AlternatingIncidence.up_from_positive {x : Instance} {higher facet : LatticeFace}
    (edge : AlternatingIncidence x higher facet) (pos : (faceCarrier x.bounds facet).2 = true) :
    canonicalFace x.bounds higher ∈ incidentFaces (x, facet) := by
  have length := edge.lengths
  have full := edge.full
  have count : facet.length = (faceCarrier x.bounds higher).1 := by unfold faceDimension at full; omega
  have next : faceDimension facet + 1 = (faceCarrier x.bounds higher).1 := by
    have positive := List.length_pos_iff.mpr (faceValid_nonempty _ _ edge.facetValid)
    unfold faceDimension
    omega
  obtain ⟨i, fits, erased⟩ := edge.omitted
  have member := (mem_cofacesInCarrier _ _ _ _ (faceValid_nonempty _ _ edge.facetValid) count).mpr
    ⟨higher, i, fits, erased, edge.higherValid, rfl, rfl⟩
  apply (member_incidentFaces edge.facetValid pos).mpr
  right
  rcases edge.carriers with same | lower
  · simp [upwardFaces, edge.matching, next, same, member]
  · have advance : faceDimension facet < x.bounds.length := by
      have le := faceCarrier_dimension_le _ _ edge.higherValid
      omega
    have notEqual : ¬ faceDimension facet + 1 = (faceCarrier x.bounds facet).1 := by rw [lower]; omega
    by_cases top : faceDimension facet + 1 = x.bounds.length
    · have carrierTop := faceCarrier_top edge.higherValid (next.symm.trans top)
      have notCurrent : x.bounds.length ≠ faceDimension facet := by omega
      simpa [upwardFaces, edge.matching, lower, advance, top, carrierTop, notCurrent] using member
    · have chosen : (faceDimension facet + 1, (faceCarrier x.bounds higher).2) = faceCarrier x.bounds higher :=
        Prod.ext next rfl
      simpa [upwardFaces, edge.matching, notEqual, lower, advance, top, chosen] using member

theorem AlternatingIncidence.up {x : Instance} (valid : x.valid .grid = true) {higher facet : LatticeFace}
    (edge : AlternatingIncidence x higher facet) :
    canonicalFace x.bounds higher ∈ incidentFaces (x, canonicalFace x.bounds facet) := by
  by_cases pos : (faceCarrier x.bounds facet).2 = true
  · simpa only [canonicalFace, pos, ↓reduceIte] using edge.up_from_positive pos
  · have wall : (faceCarrier x.bounds facet).1 < x.bounds.length := by
      have le := faceCarrier_dimension_le _ _ edge.facetValid
      by_contra! h
      exact pos (congrArg Prod.snd (faceCarrier_top edge.facetValid (by omega)))
    have newPos : (faceCarrier x.bounds (reflectFace x.bounds facet)).2 = true := by
      rw [faceCarrier_reflect_boundary edge.facetValid wall]
      simp [Bool.eq_false_iff.mpr pos]
    by_cases highWall : (faceCarrier x.bounds higher).1 < x.bounds.length
    · have neighbor := (edge.reflect valid highWall).up_from_positive newPos
      rw [canonicalFace_reflect _ _ edge.higherValid ((faceCarrier_nonempty_boundary edge.higherValid).mpr highWall)] at neighbor
      rw [show canonicalFace x.bounds facet = reflectFace x.bounds facet from ite_eq_right pos]
      exact neighbor
    · have full := edge.full
      have length := edge.lengths
      have nonempty := List.length_pos_iff.mpr (faceValid_nonempty _ _ edge.facetValid)
      have top := faceCarrier_top edge.higherValid (by have := faceCarrier_dimension_le _ _ edge.higherValid; omega)
      have rank : (faceCarrier x.bounds facet).1 = faceDimension facet := by
        rcases edge.carriers with same | lower
        · rw [same, top] at wall; omega
        · exact lower
      have next : faceDimension (reflectFace x.bounds facet) + 1 = x.bounds.length := by
        rw [top] at full
        unfold faceDimension at full ⊢
        rw [reflectFace_length]
        omega
      have newRank : faceDimension (reflectFace x.bounds facet) = (faceCarrier x.bounds (reflectFace x.bounds facet)).1 := by
        rw [faceCarrier_reflect_boundary edge.facetValid wall, rank, faceDimension, reflectFace_length]
        rfl
      have sign : faceSign x (reflectFace x.bounds facet) = some false := by
        exact faceSign_reflect_some x valid facet edge.facetValid wall true (by simpa [top] using edge.matching)
      have codim : facet.length = x.bounds.length := by
        rw [top] at full
        unfold faceDimension at full
        omega
      obtain ⟨i, fits, erased⟩ := edge.omitted
      have member := (mem_cofacesInCarrier x.bounds facet _ _ (faceValid_nonempty _ _ edge.facetValid) codim).mpr
        ⟨higher, i, fits, erased, edge.higherValid, top, rfl⟩
      have memUp : canonicalFace x.bounds higher ∈ upwardFaces x.bounds (reflectFace x.bounds facet)
          (faceCarrier x.bounds (reflectFace x.bounds facet)) (faceSign x (reflectFace x.bounds facet)) := by
        simpa [upwardFaces, sign, ← newRank, next, show x.bounds.length ≠ faceDimension (reflectFace x.bounds facet) by omega,
          show faceDimension (reflectFace x.bounds facet) < x.bounds.length by omega,
          reflectFace_twice _ _ edge.facetValid] using member
      have goal := (member_incidentFaces (reflectFace_valid _ _ edge.facetValid) newPos).mpr (Or.inr memUp)
      rw [show canonicalFace x.bounds facet = reflectFace x.bounds facet from ite_eq_right pos]
      exact goal

private theorem AlternatingIncidence.of_mem_cofaces {x : Instance} {facet neighbor : LatticeFace} {carrier : Nat × Bool}
    (good : faceValid x.bounds facet = true) (size : facet.length = carrier.1) (agree : faceSign x facet = some carrier.2)
    (member : neighbor ∈ cofacesInCarrier x.bounds facet carrier) :
    ∃ higher, AlternatingIncidence x higher facet ∧ canonicalFace x.bounds higher = neighbor := by
  obtain ⟨higher, i, fits, erased, valid, rank, eq⟩ :=
    (mem_cofacesInCarrier _ _ _ _ (faceValid_nonempty _ _ good) size).mp member
  refine ⟨higher, ⟨valid, good, ?_, ⟨i, fits, erased⟩, ?_⟩, eq⟩
  · rw [← erased, List.length_eraseIdx_of_lt fits] at size
    simpa [faceDimension, rank] using size
  · rw [rank]
    exact agree

private theorem incidence_of_upward {x : Instance} (valid : x.valid .grid = true) {face neighbor : LatticeFace}
    (good : faceValid x.bounds face = true) (pos : (faceCarrier x.bounds face).2 = true)
    (member : neighbor ∈ upwardFaces x.bounds face (faceCarrier x.bounds face) (faceSign x face)) :
    ∃ higher facet, AlternatingIncidence x higher facet ∧
      canonicalFace x.bounds higher = neighbor ∧ canonicalFace x.bounds facet = face := by
  have nonempty := List.length_pos_iff.mpr (faceValid_nonempty _ _ good)
  have canon : canonicalFace x.bounds face = face := ite_eq_left pos
  cases sign : faceSign x face with
  | none => simp [upwardFaces, sign] at member
  | some wanted =>
    simp only [upwardFaces, sign] at member
    split at member
    · rename_i allowed
      obtain ⟨dim, signEq⟩ := Bool.and_eq_true_iff.mp allowed
      have h : faceDimension face + 1 = (faceCarrier x.bounds face).1 := beq_iff_eq.mp dim
      have size : face.length = (faceCarrier x.bounds face).1 := by unfold faceDimension at h; omega
      have matched : wanted = (faceCarrier x.bounds face).2 := beq_iff_eq.mp signEq
      obtain ⟨higher, edge, eq⟩ := AlternatingIncidence.of_mem_cofaces good size (matched ▸ sign) member
      exact ⟨higher, face, edge, eq, canon⟩
    · split at member
      · rename_i allowed
        obtain ⟨dim, _⟩ := Bool.and_eq_true_iff.mp allowed
        have h : faceDimension face = (faceCarrier x.bounds face).1 := beq_iff_eq.mp dim
        split at member
        · rename_i isTop
          have top : faceDimension face + 1 = x.bounds.length := beq_iff_eq.mp isTop
          have size : face.length = x.bounds.length := by unfold faceDimension at top; omega
          cases wanted with
          | true =>
            have normalized : neighbor ∈ cofacesInCarrier x.bounds face (x.bounds.length, true) := member
            obtain ⟨higher, edge, eq⟩ := AlternatingIncidence.of_mem_cofaces good size sign normalized
            exact ⟨higher, face, edge, eq, canon⟩
          | false =>
            have wall : (faceCarrier x.bounds face).1 < x.bounds.length := by omega
            have refGood := reflectFace_valid x.bounds face good
            have refSize : (reflectFace x.bounds face).length = x.bounds.length := by rwa [reflectFace_length]
            have refSign : faceSign x (reflectFace x.bounds face) = some true :=
              faceSign_reflect_some x valid face good wall false sign
            have normalized : neighbor ∈ cofacesInCarrier x.bounds (reflectFace x.bounds face) (x.bounds.length, true) :=
              member
            obtain ⟨higher, edge, eq⟩ := AlternatingIncidence.of_mem_cofaces refGood refSize refSign normalized
            refine ⟨higher, reflectFace x.bounds face, edge, eq, ?_⟩
            rw [canonicalFace_reflect _ _ good ((faceCarrier_nonempty_boundary good).mpr wall), canon]
        · have size : face.length = faceDimension face + 1 := by unfold faceDimension; omega
          obtain ⟨higher, edge, eq⟩ := AlternatingIncidence.of_mem_cofaces good size sign member
          exact ⟨higher, face, edge, eq, canon⟩
      · simp at member

private theorem incidence_of_downward {x : Instance} (valid : x.valid .grid = true) {face neighbor : LatticeFace}
    (good : faceValid x.bounds face = true)
    (member : neighbor ∈ downwardFaces x.bounds face (faceCarrier x.bounds face) (faceSignedVertices (x, face))) :
    ∃ facet, AlternatingIncidence x face facet ∧ canonicalFace x.bounds facet = neighbor := by
  have enabled : faceDimension face = (faceCarrier x.bounds face).1 ∧ 2 ≤ face.length := by
    by_contra h
    simp [downwardFaces, h] at member
  obtain ⟨i, fits, sign, eq⟩ := (mem_downwardFaces x face neighbor _ enabled.1 enabled.2).mp member
  have nonempty : face.eraseIdx i ≠ [] := by
    intro empty
    have count := List.length_eraseIdx_of_lt fits
    rw [empty, List.length_nil] at count
    omega
  have subValid := faceValid_sublist _ _ _ good (List.eraseIdx_sublist face i) nonempty (validGrid_positive valid)
  exact ⟨face.eraseIdx i, ⟨good, subValid, enabled.1, ⟨i, fits, rfl⟩, sign⟩, eq⟩

theorem incidentFaces_reciprocal {x : Instance} (valid : x.valid .grid = true) {face neighbor : LatticeFace}
    (member : neighbor ∈ incidentFaces (x, face)) : face ∈ incidentFaces (x, neighbor) := by
  have checked := incidentFaces_checked member
  rcases (member_incidentFaces checked.1 checked.2).mp member with down | up
  · obtain ⟨facet, edge, eq⟩ := incidence_of_downward valid checked.1 down
    have reverse := edge.up valid
    rw [show canonicalFace x.bounds face = face from ite_eq_left checked.2, eq] at reverse
    exact reverse
  · obtain ⟨higher, facet, edge, higherEq, facetEq⟩ := incidence_of_upward valid checked.1 checked.2 up
    simpa only [higherEq, facetEq] using edge.down valid

theorem incidentFaces_ne_self {x : Instance} (valid : x.valid .grid = true) {face neighbor : LatticeFace}
    (member : neighbor ∈ incidentFaces (x, face)) : neighbor ≠ face := by
  have checked := incidentFaces_checked member
  intro equal
  rcases (member_incidentFaces checked.1 checked.2).mp member with down | up
  · obtain ⟨facet, edge, eq⟩ := incidence_of_downward valid checked.1 down
    have dims := congrArg faceDimension (eq.trans equal)
    rw [canonicalFace_dim] at dims
    have lengths := edge.lengths
    have p := List.length_pos_iff.mpr (faceValid_nonempty _ _ edge.facetValid)
    unfold faceDimension at dims
    omega
  · obtain ⟨higher, facet, edge, higherEq, facetEq⟩ := incidence_of_upward valid checked.1 checked.2 up
    have dims := congrArg faceDimension (higherEq.trans (equal.trans facetEq.symm))
    rw [canonicalFace_dim, canonicalFace_dim] at dims
    unfold faceDimension at dims
    have lengths := edge.lengths
    have p := List.length_pos_iff.mpr (faceValid_nonempty _ _ edge.facetValid)
    omega

theorem upwardFaces_dimension {x : Instance} (valid : x.valid .grid = true) {face neighbor : LatticeFace}
    (good : faceValid x.bounds face = true) (pos : (faceCarrier x.bounds face).2 = true)
    (member : neighbor ∈ upwardFaces x.bounds face (faceCarrier x.bounds face) (faceSign x face)) :
    faceDimension neighbor = faceDimension face + 1 := by
  obtain ⟨higher, facet, edge, high, low⟩ := incidence_of_upward valid good pos member
  rw [← high, ← low, canonicalFace_dim, canonicalFace_dim]
  have length := edge.lengths
  have nonempty := List.length_pos_iff.mpr (faceValid_nonempty _ _ edge.facetValid)
  unfold faceDimension
  omega

end TFNP.Tucker
