import TFNP.Reductions.TuckerToLeaf.CofaceCarriers

/-! # The unique upward coface of a full hemisphere face -/

namespace TFNP.Tucker

private theorem mem_cofaces_of_endpoint {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) {axis : Nat} (fits : axis < (faceSpans bounds face).length)
    {up : Bool} (valid : faceValid bounds (endpointCoface face axis up) = true) {carrier : Nat × Bool}
    (rank : faceCarrier bounds (endpointCoface face axis up) = carrier) :
    canonicalFace bounds (endpointCoface face axis up) ∈ cofacesInCarrier bounds face carrier := by
  have nonempty := faceValid_nonempty _ _ good
  have bound : axis < bounds.length := faceSpans_length bounds face good ▸ fits
  have width : axis < (if up then face.getLastD [] else face.headD []).length := by
    cases up with
    | false => exact (faceValid_point _ _ good _ (faceHead_mem face nonempty)).length_eq.symm ▸ bound
    | true => exact (faceValid_point _ _ good _ (faceLast_mem face nonempty)).length_eq.symm ▸ bound
  exact List.mem_filterMap.mpr ⟨_, endpointCoface_candidate nonempty up width, by simp [valid, rank]⟩

private theorem endpoint_of_coface {bounds : List Nat} {face neighbor : LatticeFace} {carrier : Nat × Bool}
    (good : faceValid bounds face = true) (width : face.length = carrier.1)
    (changes : carrier ≠ faceCarrier bounds face) (member : neighbor ∈ cofacesInCarrier bounds face carrier) :
    ∃ (axis : Nat) (_fits : axis < (faceSpans bounds face).length) (up : Bool),
      faceValid bounds (endpointCoface face axis up) = true ∧
        faceCarrier bounds (endpointCoface face axis up) = carrier ∧
        canonicalFace bounds (endpointCoface face axis up) = neighbor := by
  have nonempty := faceValid_nonempty _ _ good
  obtain ⟨higher, position, inside, erased, valid, rank, canonical⟩ :=
    (mem_cofacesInCarrier bounds face neighbor carrier nonempty width).mp member
  have positive := List.length_pos_iff.mpr nonempty
  have size : face.length = higher.length - 1 := by rw [← erased, List.length_eraseIdx_of_lt inside]
  have long : 2 ≤ higher.length := by omega
  have full : (faceCarrier bounds higher).1 = higher.length - 1 := by rw [rank, ← width, size]
  have candidate := erased ▸ fullFace_generated _ _ valid long full position inside
  obtain ⟨axis, up, fits, rfl⟩ := coface_different_carrier_is_endpoint nonempty candidate
    (fun eq => changes (rank.symm.trans eq))
  have bound : axis < bounds.length := by
    cases up with
    | false => exact (faceValid_point _ _ good _ (faceHead_mem face nonempty)).length_eq ▸ fits
    | true => exact (faceValid_point _ _ good _ (faceLast_mem face nonempty)).length_eq ▸ fits
  exact ⟨axis, faceSpans_length _ _ good ▸ bound, up, valid, rank, canonical⟩

private theorem cofaces_single {bounds : List Nat} {face neighbor : LatticeFace} {carrier : Nat × Bool}
    (nonempty : face ≠ []) (included : neighbor ∈ cofacesInCarrier bounds face carrier)
    (unique : ∀ q ∈ cofacesInCarrier bounds face carrier, q = neighbor) :
    (cofacesInCarrier bounds face carrier).length = 1 := by
  have permutation : (cofacesInCarrier bounds face carrier).Perm [neighbor] := by
    apply (List.perm_ext_iff_of_nodup (cofacesInCarrier_nodup _ _ nonempty _) (by simp)).mpr
    intro q
    exact ⟨fun h => List.mem_singleton.mpr (unique _ h), fun h => (List.mem_singleton.mp h).symm ▸ included⟩
  exact permutation.length_eq

private theorem full_boundary_no_other_wall {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (full : faceDimension face = (faceCarrier bounds face).1)
    (wall : faceDimension face < bounds.length) {j : Nat}
    (stationary : ∀ i (hi : i < (faceSpans bounds face).length), i ≤ faceDimension face →
      ((faceSpans bounds face)[i]'hi).stationary = true → i = j) :
    ∀ i (hi : i < (faceSpans bounds face).length), i ≠ j → ((faceSpans bounds face)[i]'hi).wall = false := by
  intro i hi different
  apply Bool.eq_false_iff.mpr
  intro wallI
  have span := faceValid_spans _ _ good _ (List.getElem_mem hi)
  have rankI : i ≤ faceDimension face := by
    by_contra! after
    have old : faceCarrier bounds face = (faceDimension face, (faceCarrier bounds face).2) := Prod.ext full.symm rfl
    have side := (farthestSide_spec (boundary_axes_spec good old wall).1).2 i hi after
    exact AxisSpan.wall_has_side _ span wallI side
  exact different (stationary i hi rankI (AxisSpan.stationary_of_wall span wallI))

theorem nextHemisphere_cofaces_length {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (full : faceDimension face = (faceCarrier bounds face).1)
    (next : faceDimension face + 1 < bounds.length) (sign : Bool) :
    (cofacesInCarrier bounds face (faceDimension face + 1, sign)).length = 1 := by
  let d := faceDimension face
  let axes := faceSpans bounds face
  have nonempty := faceValid_nonempty _ _ good
  have count := List.length_pos_iff.mpr nonempty
  have width : face.length = d+1 := by unfold d faceDimension; omega
  have old : faceCarrier bounds face = (d, (faceCarrier bounds face).2) := Prod.ext full.symm rfl
  have within : d+1 < axes.length := faceSpans_length _ _ good ▸ next
  have wall : d < bounds.length := by omega
  obtain ⟨j, hj, _, _, stationary⟩ := full_boundary_unique_wall good full wall
  have ⟨valid, target⟩ := endpointCoface_later_carrier good old (Nat.lt_succ_self d) within sign
  have included := mem_cofaces_of_endpoint good within valid target
  apply cofaces_single nonempty included
  intro neighbor member
  have changes : (d+1, sign) ≠ faceCarrier bounds face := fun eq => by
    have same := congrArg Prod.fst eq
    change d + 1 = (faceCarrier bounds face).1 at same
    rw [← full] at same
    omega
  obtain ⟨axis, fits, up, valid, rank, canonical⟩ := endpoint_of_coface good width changes member
  by_cases after : d < axis
  · have same := (endpointCoface_later_carrier good old after fits up).2.symm.trans rank
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact canonical.symm
  · have fixed : (axes[axis]'fits).stationary = true :=
      beq_iff_eq.mpr ((endpointCoface_valid_iff good axis fits up).mp valid).1
    have eq := stationary axis fits (Nat.le_of_not_gt after) fixed
    subst axis
    have noWall := (endpointCoface_noWall good hj up valid).mpr
      (full_boundary_no_other_wall good full wall stationary)
    have top := (faceCarrier_eq_box_iff_noWall valid).mpr noWall
    rw [top] at rank
    have impossible := congrArg Prod.fst rank
    change bounds.length = d+1 at impossible
    omega

theorem box_cofaces_length {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (full : faceDimension face = (faceCarrier bounds face).1)
    (top : faceDimension face + 1 = bounds.length) :
    (cofacesInCarrier bounds face (bounds.length, true)).length = 1 := by
  let d := faceDimension face
  let axes := faceSpans bounds face
  have nonempty := faceValid_nonempty _ _ good
  have count := List.length_pos_iff.mpr nonempty
  have width : face.length = bounds.length := by unfold faceDimension at top; omega
  have wall : d < bounds.length := by omega
  obtain ⟨j, hj, _, atWall, stationary⟩ := full_boundary_unique_wall good full wall
  let span := axes[j]'hj
  have limits := faceValid_spans _ _ good span (List.getElem_mem hj)
  have fixed : span.lower = span.upper := beq_iff_eq.mp (AxisSpan.stationary_of_wall limits atWall)
  have pos := limits.1
  change span.wall = true at atWall
  have ends : span.upper = 0 ∨ span.lower = 2 * span.middle := by
    simpa only [AxisSpan.wall, Bool.or_eq_true, beq_iff_eq] using atWall
  let inward : Bool := span.upper == 0
  have inside : (if inward then span.upper < 2 * span.middle else 0 < span.lower) := by
    simp only [inward, beq_iff_eq]
    split <;> omega
  have valid := (endpointCoface_valid_iff good j hj inward).mpr ⟨fixed, inside⟩
  have noWall := (endpointCoface_noWall good hj inward valid).mpr (full_boundary_no_other_wall good full wall stationary)
  have target := (faceCarrier_eq_box_iff_noWall valid).mpr noWall
  have included := mem_cofaces_of_endpoint good hj valid target
  apply cofaces_single nonempty included
  intro neighbor member
  have changes : (bounds.length, true) ≠ faceCarrier bounds face := fun eq => by
    have ranks := congrArg Prod.fst eq
    change bounds.length = (faceCarrier bounds face).1 at ranks
    rw [← full] at ranks
    omega
  obtain ⟨axis, fits, up, valid, rank, canonical⟩ := endpoint_of_coface good width changes member
  have removed := (endpointCoface_noWall good fits up valid).mp ((faceCarrier_eq_box_iff_noWall valid).mp rank)
  have hit : j = axis := by
    by_contra different
    have eq := removed j hj different
    change span.wall = false at eq
    rw [atWall] at eq
    contradiction
  subst axis
  have move := ((endpointCoface_valid_iff good j hj up).mp valid).2
  change (if up then span.upper < 2 * span.middle else 0 < span.lower) at move
  have eq : up = inward := by
    cases up with
    | false =>
      change 0 < span.lower at move
      have nz : span.upper ≠ 0 := by omega
      simp [inward, nz]
    | true =>
      change span.upper < 2 * span.middle at move
      have zero : span.upper = 0 := by omega
      simp [inward, zero]
  rw [eq] at canonical
  exact canonical.symm

end TFNP.Tucker
