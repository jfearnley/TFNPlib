import TFNP.Reductions.TuckerToLeaf.WireDegree
import TFNP.Reductions.TuckerToLeaf.ReductionProof

/-! # Degree-one faces in the Tucker parity graph -/

namespace TFNP.Tucker

/-- The coface counts for a facet in its carrier and for a full face entering the next
hemisphere or the box. -/
structure CofaceCounts (bounds : List Nat) : Prop where
  sameCarrier : ∀ face, faceValid bounds face = true →
    faceDimension face + 1 = (faceCarrier bounds face).1 →
    (cofacesInCarrier bounds face (faceCarrier bounds face)).length = 2
  nextHemisphere : ∀ face, faceValid bounds face = true →
    faceDimension face = (faceCarrier bounds face).1 → faceDimension face + 1 < bounds.length →
    ∀ sign, (cofacesInCarrier bounds face (faceDimension face + 1, sign)).length = 1
  box : ∀ face, faceValid bounds face = true →
    faceDimension face = (faceCarrier bounds face).1 → faceDimension face + 1 = bounds.length →
    (cofacesInCarrier bounds face (bounds.length, true)).length = 1

private theorem up_full {bounds : List Nat} {face : LatticeFace} (counts : CofaceCounts bounds)
    (good : faceValid bounds face = true) (full : faceDimension face = (faceCarrier bounds face).1)
    (wall : faceDimension face < bounds.length) (sign : Bool) :
    (upwardFaces bounds face (faceCarrier bounds face) (some sign)).length = 1 := by
  have next : (faceDimension face + 1 == (faceCarrier bounds face).1) = false := by simp [← full]
  have enabled : ((faceDimension face == (faceCarrier bounds face).1) &&
      decide (faceDimension face < bounds.length)) = true := by simp [← full, wall]
  simp only [upwardFaces, next, Bool.false_and, Bool.false_eq_true, ↓reduceIte, enabled]
  split
  · rename_i top
    have rankTop : faceDimension face + 1 = bounds.length := beq_iff_eq.mp top
    cases sign
    · have boundary : (faceCarrier bounds face).1 < bounds.length := full ▸ wall
      have reflected := faceCarrier_reflect_boundary good boundary
      have sameDim : faceDimension (reflectFace bounds face) = faceDimension face := by
        simp [faceDimension, reflectFace_length]
      have reflectedFull : faceDimension (reflectFace bounds face) =
          (faceCarrier bounds (reflectFace bounds face)).1 := by rw [sameDim, reflected]; exact full
      exact counts.box (reflectFace bounds face) (reflectFace_valid _ _ good) reflectedFull
        (by rw [sameDim, rankTop])
    · exact counts.box _ good full rankTop
  · rename_i below
    have different : faceDimension face + 1 ≠ bounds.length := fun eq => below (beq_iff_eq.mpr eq)
    exact counts.nextHemisphere _ good full (by omega) sign

private theorem down_unless_full {x : Instance} (face : LatticeFace)
    (notFull : faceDimension face ≠ (faceCarrier x.bounds face).1) :
    downwardFaces x.bounds face (faceCarrier x.bounds face) (faceSignedVertices (x, face)) = [] := by
  simp [downwardFaces, notFull]

private theorem down_of_alternating {x : Instance} {face : LatticeFace} {sign : Bool}
    (alt : faceSign x face = some sign) (full : faceDimension face = (faceCarrier x.bounds face).1)
    (long : 2 ≤ face.length) :
    (downwardFaces x.bounds face (faceCarrier x.bounds face) (faceSignedVertices (x, face))).length = 1 := by
  have labelsAlt := alternatingLabels_of_alternatingSign (faceLabels x face) sign alt
  have signs := ((alternatingFrom_iff sign _).mp (Bool.and_eq_true_iff.mp labelsAlt).1).2
  have clean : hasComplement (faceLabels x face) = false := by
    apply (hasComplement_eq_false _).mpr
    intro a ha b hb same
    have inject : ∀ a ∈ faceLabels x face, ∀ b ∈ faceLabels x face, a.1 = b.1 → a = b :=
      List.inj_on_of_nodup_map (alternatingLabels_distinct labelsAlt)
    exact congrArg Prod.snd (inject a ha b hb same)
  rw [downwardFaces_length_eq _ _ _ full long]
  apply signedFacetPorts_of_alternating _ _ _ (faceSignedVertices_ordered x face) clean signs
  simpa only [List.length_map, faceSignedVertices_length] using long

private theorem down_nonalt_ne_one {x : Instance} {face : LatticeFace}
    (noSign : faceSign x face = none) (clean : hasComplement (faceLabels x face) = false) :
    (downwardFaces x.bounds face (faceCarrier x.bounds face) (faceSignedVertices (x, face))).length ≠ 1 := by
  by_cases enabled : faceDimension face = (faceCarrier x.bounds face).1 ∧ 2 ≤ face.length
  · rw [downwardFaces_length_eq _ _ _ enabled.1 enabled.2]
    let labels := faceLabels x face
    change (signedFacetPorts (faceCarrier x.bounds face).2 labels).length ≠ 1
    have sorted := faceSignedVertices_ordered x face
    have noChain : ¬(labels.map Prod.snd).IsChain (· ≠ ·) := by
      intro chain
      change alternatingSign labels = none at noSign
      have nonempty : labels ≠ [] := by
        apply List.length_pos_iff.mp
        change 0 < (faceLabels x face).length
        simp only [List.length_map, faceSignedVertices_length]
        omega
      cases listed : labels with
      | nil => exact nonempty listed
      | cons first rest =>
        have alt : alternatingLabels first.2 labels = true := by
          rw [alternatingLabels_eq _ _ sorted clean, alternatingFrom_iff]
          refine ⟨?_, chain⟩
          change ∀ s ∈ (labels.map Prod.snd).head?, s = first.2
          rw [listed]
          simp
        have signEq := alternatingSign_of_alternatingLabels labels first.2 nonempty alt
        rw [noSign] at signEq
        contradiction
    intro one
    have ports : signedFacetPorts (faceCarrier x.bounds face).2 labels ≠ [] := by
      intro eq
      simp [eq] at one
    have two := signedFacetPorts_of_almost_alternating _ _ sorted clean noChain ports
    rw [two] at one
    contradiction
  · simp [downwardFaces, enabled]

private theorem up_nonfull {bounds : List Nat} {face : LatticeFace} (counts : CofaceCounts bounds)
    (good : faceValid bounds face = true) (notFull : faceDimension face ≠ (faceCarrier bounds face).1)
    (sign : Bool) :
    (upwardFaces bounds face (faceCarrier bounds face) (some sign)).length ∈ [0, 2] := by
  simp only [upwardFaces]
  split
  · rename_i enabled
    simp only [Bool.and_eq_true, beq_iff_eq] at enabled
    simp [counts.sameCarrier _ good enabled.1]
  · simp [notFull]

theorem incidentFaces_length_le_two {x : Instance} (valid : x.valid .grid = true)
    (counts : CofaceCounts x.bounds) (face : LatticeFace) : (incidentFaces (x, face)).length ≤ 2 := by
  simp only [incidentFaces]
  split
  · rename_i checked
    have good := (Bool.and_eq_true_iff.mp checked).1
    change (_ ++ upwardFaces x.bounds face (faceCarrier x.bounds face) (faceSign x face)).length ≤ 2
    rw [List.length_append]
    cases eq : faceSign x face with
    | none => simpa only [upwardFaces, List.length_nil, Nat.add_zero] using
        downwardFaces_length_le_two x face (faceCarrier x.bounds face)
    | some sign =>
      by_cases full : faceDimension face = (faceCarrier x.bounds face).1
      · have rank := faceCarrier_dimension_le _ _ good
        have wall : faceDimension face < x.bounds.length := by
          by_contra! later
          have interior : faceDimension face = x.bounds.length := by omega
          rw [fullInterior_not_alternating x face (validGrid_nonempty valid) interior] at eq
          contradiction
        rw [up_full counts good full wall sign]
        by_cases long : 2 ≤ face.length
        · rw [down_of_alternating eq full long]
        · simp [downwardFaces, full, long]
      · rw [down_unless_full face full]
        have length := up_nonfull counts good full sign
        simp only [List.mem_cons, List.not_mem_nil, or_false] at length
        simp only [List.length_nil, Nat.zero_add]
        omega
  · simp

theorem incidentFaces_one_has_complement {x : Instance} (valid : x.valid .grid = true)
    (counts : CofaceCounts x.bounds) {face : LatticeFace} (nonstart : face ≠ startFace x.bounds)
    (degree : (incidentFaces (x, face)).length = 1) :
    (complementaryFacePair (x, face)).isSome = true := by
  by_cases complement : hasComplement (faceLabels x face) = true
  · obtain ⟨a, ha, finds⟩ := List.any_eq_true.mp complement
    obtain ⟨b, hb, opposite⟩ := List.any_eq_true.mp finds
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((faceLabels_perm x face).mem_iff.mp ha)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((faceLabels_perm x face).mem_iff.mp hb)
    exact complementaryFacePair_exists x face ⟨p, hp, q, hq, opposite⟩
  have clean := Bool.eq_false_iff.mpr complement
  simp only [incidentFaces] at degree
  split at degree
  · rename_i checked
    obtain ⟨good, pos⟩ := Bool.and_eq_true_iff.mp checked
    change (_ ++ upwardFaces x.bounds face (faceCarrier x.bounds face) (faceSign x face)).length = 1 at degree
    rw [List.length_append] at degree
    cases eq : faceSign x face with
    | none => exact (down_nonalt_ne_one eq clean (by simpa [eq, upwardFaces] using degree)).elim
    | some sign =>
      rw [eq] at degree
      by_cases full : faceDimension face = (faceCarrier x.bounds face).1
      · have rank := faceCarrier_dimension_le _ _ good
        have wall : faceDimension face < x.bounds.length := by
          by_contra! later
          have interior : faceDimension face = x.bounds.length := by omega
          rw [fullInterior_not_alternating x face (validGrid_nonempty valid) interior] at eq
          contradiction
        rw [up_full counts good full wall sign] at degree
        by_cases long : 2 ≤ face.length
        · rw [down_of_alternating eq full long] at degree
          contradiction
        · have dimZero : faceDimension face = 0 := by unfold faceDimension; omega
          have rankZero : faceCarrier x.bounds face = (0, true) := Prod.ext (full.symm.trans dimZero) pos
          exact (nonstart (carrier_zero_eq_start valid good rankZero)).elim
      · rw [down_unless_full face full, List.length_nil, Nat.zero_add] at degree
        have length := up_nonfull counts good full sign
        rw [degree] at length
        simp at length
  · contradiction

open PTime.Encoding in
theorem leafComplement_of_cofaceCounts (x : Instance) (bits : Bits) (valid : x.valid .grid = true)
    (counts : CofaceCounts x.bounds) (nonstart : bits ≠ encodeFace (x, startFace x.bounds))
    (degree : (mutualGraphNeighbors (x, bits)).length = 1) :
    (complementaryFacePair (x, decodeFace (x, bits))).isSome = true := by
  have listed := candidates_nonempty_of_degree x bits degree
  have exactCode : encodeFace (x, decodeFace (x, bits)) = bits := by
    by_contra invalid
    exact listed (by simp [graphCandidates, invalid])
  have good : faceValid x.bounds (decodeFace (x, bits)) = true := by
    by_contra invalid
    exact listed (by simp [graphCandidates, incidentFaces, invalid])
  have away : decodeFace (x, bits) ≠ startFace x.bounds := by
    intro eq
    exact nonstart (exactCode.symm.trans (congrArg (fun f => encodeFace (x, f)) eq))
  have lengths := mutualGraphNeighbors_encoded_length valid good (incidentFaces_length_le_two valid counts)
  rw [exactCode, degree] at lengths
  exact incidentFaces_one_has_complement valid counts away lengths.symm

/-- Only the geometric coface counts are needed to obtain the certified reduction. -/
noncomputable def toLeafOfCofaceCounts
    (counts : ∀ x : Instance, x.valid .grid = true → CofaceCounts x.bounds) :
    Reduction (problem .grid) Leaf.problem :=
  toLeafOfParityGraph fun x bits valid => leafComplement_of_cofaceCounts x bits valid (counts x valid)

end TFNP.Tucker
