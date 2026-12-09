import TFNP.Reductions.TuckerToLeaf.ReciprocalEdges

/-! # Distinct facets remain distinct in the antipodal quotient -/

namespace TFNP.Tucker

private theorem negativeCarrier_boundary {bounds : List Nat} {face : LatticeFace}
    (valid : faceValid bounds face = true) (negative : ¬(faceCarrier bounds face).2 = true) :
    (faceCarrier bounds face).1 < bounds.length := by
  have le := faceCarrier_dimension_le bounds face valid
  by_contra! h
  exact negative (congrArg Prod.snd (faceCarrier_top valid (by omega)))

private theorem wallPoint_no_reflection {bounds : List Nat} {large : LatticeFace}
    (valid : faceValid bounds large = true) (positive : ∀ b ∈ bounds, 0 < b)
    {point : LatticePoint} (inside : point ∈ large) (wall : refinedBoundary (point.zip bounds) = true) :
    reflectPoint bounds point ∉ large := by
  intro opposite
  obtain ⟨⟨v, b⟩, member, chosen⟩ := List.any_eq_true.mp wall
  have zip := reflectPoint_zip bounds point (faceValid_point bounds large valid point inside).length_eq
  have paired : ((v, b), (2*b-v, b)) ∈ (point.zip bounds).zip ((reflectPoint bounds point).zip bounds) := by
    rw [zip, refinedReflect]
    rw [show (point.zip bounds).zip ((point.zip bounds).map (fun (v, b) => (2*b-v,b))) =
      (point.zip bounds).map (fun (v,b) => ((v,b),(2*b-v,b))) from by
        calc
          _ = (point.zip bounds).map (fun a => (a, match a with | (v,b) => (2*b-v,b))) := by
            simpa only [List.map_id, id] using (List.zip_map' (f := id)
              (g := fun (v,b) => (2*b-v,b)) (l := point.zip bounds))
          _ = _ := by
            apply List.map_congr_left
            rintro ⟨_, _⟩ _
            rfl]
    exact List.mem_map.mpr ⟨(v, b), member, rfl⟩
  have near := faceValid_vertices_near bounds large valid point _ inside opposite _ paired
  have pos := positive b (List.of_mem_zip member).2
  change (v == 0 || v == 2*b) = true at chosen
  simp only [Bool.or_eq_true, beq_iff_eq] at chosen
  change v ≤ 2*b-v+1 ∧ 2*b-v ≤ v+1 at near
  omega

private theorem reflected_subface_impossible {bounds : List Nat} {large small : LatticeFace}
    (validL : faceValid bounds large = true) (validS : faceValid bounds small = true)
    (positive : ∀ b ∈ bounds, 0 < b) (wall : (faceCarrier bounds small).1 < bounds.length)
    (subset : small.Sublist large) (mirror : (reflectFace bounds small).Sublist large) : False := by
  let p := small.headD []
  have mem : p ∈ small := faceHead_mem small (faceValid_nonempty _ _ validS)
  apply wallPoint_no_reflection validL positive (subset.subset mem) (facePoint_refinedBoundary _ _ validS wall p mem)
  exact mirror.subset (List.mem_reverse.mpr (List.mem_map.mpr ⟨p, mem, rfl⟩))

theorem canonicalFace_injective_on_subfaces {bounds : List Nat} {large a b : LatticeFace}
    (valid : faceValid bounds large = true) (aOK : faceValid bounds a = true) (bOK : faceValid bounds b = true)
    (positive : ∀ b ∈ bounds, 0 < b) (subA : a.Sublist large) (subB : b.Sublist large)
    (same : canonicalFace bounds a = canonicalFace bounds b) : a = b := by
  by_cases posA : (faceCarrier bounds a).2 = true <;> by_cases posB : (faceCarrier bounds b).2 = true
  · exact (ite_eq_left posA).symm.trans (same.trans (ite_eq_left posB))
  · have equal : a = reflectFace bounds b := (ite_eq_left posA).symm.trans (same.trans (ite_eq_right posB))
    exact (reflected_subface_impossible valid bOK positive (negativeCarrier_boundary bOK posB) subB (equal ▸ subA)).elim
  · have equal : reflectFace bounds a = b := (ite_eq_right posA).symm.trans (same.trans (ite_eq_left posB))
    exact (reflected_subface_impossible valid aOK positive (negativeCarrier_boundary aOK posA) subA (equal.symm ▸ subB)).elim
  · have equal : reflectFace bounds a = reflectFace bounds b := (ite_eq_right posA).symm.trans (same.trans (ite_eq_right posB))
    rw [← reflectFace_twice bounds a aOK, ← reflectFace_twice bounds b bOK, equal]

theorem validFace_nodup {bounds : List Nat} {face : LatticeFace} (valid : faceValid bounds face = true) :
    face.Nodup := by
  have chain : (face.map List.sum).IsChain (· < ·) :=
    (List.isChain_map _).mpr ((faceValid_ordered _ _ valid).imp (fun _ _ h => h.sum_lt))
  have strict := List.pairwise_map.mp (List.isChain_iff_pairwise.mp chain)
  exact strict.imp (fun h eq => h.ne (congrArg List.sum eq))

theorem eraseIdx_injective_on_valid {bounds : List Nat} {face : LatticeFace}
    (valid : faceValid bounds face = true) {i j : Nat} (hi : i < face.length)
    (eq : face.eraseIdx i = face.eraseIdx j) : i = j := by
  by_contra different
  have present : face[i] ∈ face.eraseIdx j := List.mem_eraseIdx_iff_getElem.mpr ⟨i, hi, different, rfl⟩
  rw [← eq] at present
  obtain ⟨other, fits, ne, equal⟩ := List.mem_eraseIdx_iff_getElem.mp present
  exact ne ((validFace_nodup valid).eq_of_getElem_eq fits hi equal)

theorem downwardFaces_nodup {x : Instance} {face : LatticeFace} (valid : x.valid .grid = true)
    (good : faceValid x.bounds face = true) (carrier : Nat × Bool) :
    (downwardFaces x.bounds face carrier (faceSignedVertices (x, face))).Nodup := by
  unfold downwardFaces
  split
  · rename_i enabled
    have long := (Bool.and_eq_true_iff.mp enabled).2
    have long : 2 ≤ face.length := of_decide_eq_true long
    let vertices := faceSignedVertices (x, face)
    let emit (i : Nat) := vertices[i]?.map fun (_, original) => canonicalFace x.bounds (face.eraseIdx original)
    let ports := signedFacetPorts carrier.2 (vertices.map Prod.fst)
    change (ports.filterMap emit).Nodup
    have portsDistinct : ports.Nodup := List.Nodup.filter _ List.nodup_range
    apply portsDistinct.filterMap
    intro i j out hi hj
    cases h : vertices[i]? with
    | none => simp [emit, h] at hi
    | some a =>
      cases k : vertices[j]? with
      | none => simp [emit, k] at hj
      | some b =>
        have left : canonicalFace x.bounds (face.eraseIdx a.2) = out := by simpa [emit, h] using hi
        have right : canonicalFace x.bounds (face.eraseIdx b.2) = out := by simpa [emit, k] using hj
        have aFits := faceSignedVertices_index x face a (List.mem_of_getElem? h)
        have bFits := faceSignedVertices_index x face b (List.mem_of_getElem? k)
        have pos := validGrid_positive valid
        have subA := List.eraseIdx_sublist face a.2
        have subB := List.eraseIdx_sublist face b.2
        have nonempty {i : Nat} (fits : i < face.length) : face.eraseIdx i ≠ [] := by
          intro nil
          have len := List.length_eraseIdx_of_lt fits
          rw [nil, List.length_nil] at len
          omega
        have aOK := faceValid_sublist _ _ _ good subA (nonempty aFits) pos
        have bOK := faceValid_sublist _ _ _ good subB (nonempty bFits) pos
        have erased := canonicalFace_injective_on_subfaces good aOK bOK pos subA subB (left.trans right.symm)
        have index := eraseIdx_injective_on_valid good aFits erased
        have indices : (vertices.map Prod.snd).Nodup :=
          (List.nodup_range').perm (faceSignedVertices_indices x face).symm
        have read : (vertices.map Prod.snd)[i]? = (vertices.map Prod.snd)[j]? := by simp [h, k, index]
        have width := (List.getElem?_eq_some_iff.mp h).choose
        exact indices.eq_of_getElem?_eq (by simpa using width) read
  · simp

end TFNP.Tucker
